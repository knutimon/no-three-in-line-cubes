"""Generate the geometric coverage proof from a few linear projections.
Python supplies candidate directions. All inequalities and final membership
claims are proved by Lean, which never trusts the Python computation."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from celler import projections,vertices,form,plus,dot,overlaps,product
dirs=[(0,1,1),(1,0,1),(1,1,0),(1,-1,0),(1,0,-1),(0,1,-1)]
def vec(v):
    return '⟨'+','.join(map(str,v))+'⟩'
def image(d,e):
    return tuple(plus(v,d,dot(form(d),v)) for v in vertices[e])
def cuts(d,e,f):
    bound={u:(a,b) for u,a,b in projections(image(d,e),f)}
    base=[(1,0,0),(0,1,0),(0,0,1)]
    candidates=set(product(*(range(bound[u][0]+1,bound[u][1]) for u in base)))
    good={v for v,a in overlaps(d,e) if a==f}
    assert candidates>=good
    used=list(base)
    while candidates!=good:
        nr,w,u=min((sum(bound[u][0]<dot(u,v)<bound[u][1] for v in candidates),sum(map(abs,u)),u) for u in bound)
        assert nr<len(candidates)
        used.append(u)
        candidates={v for v in candidates if bound[u][0]<dot(u,v)<bound[u][1]}
    return [(u,*bound[u]) for u in used]
def lin(u):
    out=''
    for v,ch in zip(u,'xyz'):
        for _ in range(abs(v)):
            out+=(('+' if out else '') if v>0 else '-')+'s.'+ch
    return out
start='''import TileOffsets

/- For each of six directions and six source ranks, the reflected interior
   only meets tiles in the given list. Each cut below is an integer linear
   projection. Multiplying by the positive size p reduces its proof to
   linear inequalities in the source and target coordinates. The candidate
   cuts and lists are computed separately and are checked here in Lean. -/
namespace Cube.Tiles

set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

private theorem scaleCut {p a x b : ℤ} (hp : 0 < p)
    (h : p*a < p*x ∧ p*x < p*b) : a < x ∧ x < b :=
  ⟨(mul_lt_mul_iff_right₀ hp).mp h.1, (mul_lt_mul_iff_right₀ hp).mp h.2⟩

private theorem rankCase {e : ℕ} (he : e < 6) :
    e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 := by omega

'''
def piece(i,e,f=None):
    d=dirs[i]
    direct=f is None
    name=f'piece{i}{e}' + ('' if direct else str(f))
    targf='f' if direct else str(f)
    fs=' {f : ℕ} (hf : f < 6)' if direct else ''
    body=f'''private theorem {name} {{p : ℤ}} {{u w s : V}}{fs} (hp : 0 < p)
    (hu : inner p {e} u) (hw : inner p {targf} w)
    (h : reflected {vec(d)} u = add (sm p s) w) :
    (⟨s,{targf}⟩ : Tile) ∈ offsets{i} {e} := by
  have hx := congrArg Pt.x h
  have hy := congrArg Pt.y h
  have hz := congrArg Pt.z h
  simp [inner, order, reflected, lin, step, sm, add] at hu hw hx hy hz
'''
    if direct:
        (v,fi),=overlaps(d,e)
        proj=[(u,a-1,a+1) for u,a in zip([(1,0,0),(0,1,0),(0,0,1)],v)]
    else:
        proj=cuts(d,e,f)
    for j,(u,a,b) in enumerate(proj):
        body+=f'''  have c{j} : {a} < {lin(u)} ∧ {lin(u)} < {b} := by
    apply scaleCut hp
'''
        if j>=3: body+='    simp only [mul_add, mul_sub]\n'
        body+='    omega\n'
    if direct:
        body+=f'''  have se : s = ({vec(v)} : V) := by ext <;> dsimp <;> omega
  subst s
  simp only [mul_zero, mul_one, mul_neg] at hx hy hz
  simp [offsets{i}]
  rcases rankCase hf with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [order] at hw ⊢ <;> omega

'''
    else:body+=f'''  clear hu hw hx hy hz h
  cases s
  simp [offsets{i}] at *
  omega

'''
    return body
def lemma(i,e):
    if i<4:return piece(i,e)
    s=''.join(piece(i,e,f) for f in range(6))
    s+=f'''private theorem piece{i}{e} {{p : ℤ}} {{u w s : V}} {{f : ℕ}} (hf : f < 6) (hp : 0 < p)
    (hu : inner p {e} u) (hw : inner p f w)
    (h : reflected {vec(dirs[i])} u = add (sm p s) w) :
    (⟨s,f⟩ : Tile) ∈ offsets{i} {e} := by
  rcases rankCase hf with rfl|rfl|rfl|rfl|rfl|rfl
'''
    for f in range(6): s+=f'  · exact piece{i}{e}{f} hp hu hw h\n'
    return s+'\n'
def final():
    s='''theorem shapes {p : ℤ} {d u w s : V} {e f : ℕ} (hp : 0 < p) (hd : d ∈ dirs)
    (he : e < 6) (hf : f < 6) (hu : inner p e u) (hw : inner p f w)
    (h : reflected d u = add (sm p s) w) : (⟨s,f⟩ : Tile) ∈ offsets d e := by
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases rankCase he with rfl|rfl|rfl|rfl|rfl|rfl
'''
    for i in range(6):
        for e in range(6):s+=f'  · exact piece{i}{e} hf hp hu hw h\n'
    return s+'\n#print axioms shapes\n'
s = start + ''.join(lemma(i,e) for i,e in product(range(6), repeat=2)) + final() + '\nend Cube.Tiles\n'
Path('generated/TileShapes.lean').write_text(s, encoding='utf-8')
