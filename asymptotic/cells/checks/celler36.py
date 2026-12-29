from celler import load,check
from fractions import Fraction
from pathlib import Path
from hashlib import sha256

m,k=36,8
assert sha256(Path('tables/e_36_8.bin').read_bytes()).hexdigest()=='b05311b26e884aedd9ea8aaac7dc618cc3850e0c439f6bb68741b9125eaaba5c'
cells,pairs=load(m,k,'tables/e_36_8.bin')
print('selected',len(cells),'pairs',len(pairs),'constant',Fraction(len(cells),6*m*(m+k)**2))
good=check(m,k,cells,pairs,(4,22,22))
bad=check(m,k,cells,pairs,(4,4,4))
assert (len(cells),len(pairs))==(452140,38816)
assert good==(76522,0) and bad==(82821,10772)
