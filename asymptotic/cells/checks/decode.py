"""Read the Lean numeral in spatial order and reassemble the original bytes."""
import hashlib
from pathlib import Path
import re
import sys
from fractions import Fraction

def verify(M,K):
    assert 0 < M and 0 <= K < M
    L=M+K
    text=Path(f'../lean/Data{M}.lean').read_text()
    m=re.search(rf'def bits{M} : ℕ := 0x([0-9a-f]+)\n',text)
    bits=int(m[1],16)
    N=bin(bits).count("1")
    assert bits.bit_length()<=6*L**3
    word=bits.to_bytes((6*L**3+7)//8,'little')
    b=bytearray(6*M**3)
    for ix,v in enumerate(word):
        while v:
            low=v&-v
            xyz,e=divmod(8*ix+low.bit_length()-1,6)
            xy,z=divmod(xyz,L)
            x,y=divmod(xy,L)
            adr=6*((x%M*M+y%M)*M+z%M)+e
            slot=(x//M)+2*(y//M)+4*(z//M)
            b[adr] |= 1<<slot
            v-=low
    assert b==Path(f'tables/e_{M}_{K}.bin').read_bytes()
    print(f'M={M} L={L} N={N} fraction={Fraction(N,6*M*L*L)} sha256={hashlib.sha256(b).hexdigest()}')
if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without -O')
    verify(int(sys.argv[1]),int(sys.argv[2]))
