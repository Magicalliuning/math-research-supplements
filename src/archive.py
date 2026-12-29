"""Authenticity and input extraction. No code from the source archive is executed."""
import hashlib,sys,zipfile
from pathlib import Path
import gzip,json
from form import req
base=Path(__file__).resolve().parents[1]
path=base/'external'/'zenodo.zip'
def clean_bytes(b):
    req(len(b)==11525933,'archive length')
    req(hashlib.md5(b).hexdigest()=='57465ff75ca8e96799403ed35ff06128','Zenodo checksum')
    s=hashlib.sha256(b).hexdigest()
    req(s=='b18b5db30a669013be88d80d8f87475219fc2c1e57ab284cefcd5ad6837521cb','pinned SHA256')
    print('PASS source Zenodo 10.5281/zenodo.25440494 bytes',len(b),'SHA256',s)
def run(write=False):
    clean_bytes(path.read_bytes())
    with zipfile.ZipFile(path) as z:
        lines=z.read('SHA256SUMS.txt').decode('ascii').splitlines()
        expected={x[66:]:x[:64] for x in lines}
        req(len(expected)==len(lines)==40 and len(z.namelist())==41 and set(expected)|{'SHA256SUMS.txt'}==set(z.namelist()),'inventory')
        for rel,s in expected.items():
            req(s==hashlib.sha256(z.read(rel)).hexdigest(),'SHA256 '+rel)
        print('PASS full embedded manifest',len(lines),'files')
        for rank,n in [(4,3),(5,9),(6,5)]:
            for name in ['caps'+str(i) for i in range(n)]+['fiber']:
                rel=f'zeta{rank}/{name}.json.gz'
                out=base/'data'/rel
                if write and not out.exists():
                    out.parent.mkdir(parents=True,exist_ok=True)
                    with out.open('xb') as f:f.write(z.read(rel))
                req(out.read_bytes()==z.read(rel),'data mismatch '+rel)
                print('PASS',rel,expected[rel])
if __name__=='__main__':run('--extract' in sys.argv)
