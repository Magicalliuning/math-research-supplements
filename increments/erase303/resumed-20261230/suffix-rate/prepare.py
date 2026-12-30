"""Stage the exact OMA modules for the standalone checks, starting in a clean directory."""
from pathlib import Path
from hashlib import sha256
from urllib.request import urlopen
oma="lefttosolve2/open-math-agents/0f33da402924bd578cce57674ccdaea0afcdb649/"
def get(path, digest):
    with urlopen("https://raw.githubusercontent.com/"+path,timeout=60) as r:
        src=r.read()
    if sha256(src).hexdigest()!=digest:
        raise ValueError("Unexpected revision of "+path)
    return src.decode()
def stage(path, text):
    p=Path(path+".lean")
    p.parent.mkdir(exist_ok=True)
    with p.open("x",encoding="utf-8") as f:
        f.write(text)
def prepare():
    s=get(oma+"statements/oeis-a303462.lean","f6f1e201a69b268f3e68959708ba67a4caec739ed82c2494c76caa41698ee717")
    s=s.replace('theorem main : Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m} := by\n  sorry','def Target : Prop := Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}')
    if 'sorry' in s:
        raise ValueError("Unexpected statement")
    stage("OMAStatements/S_oeis_a303462",s)
    r=get(oma+"reductions/oeis-a303462.R1.lean","ca01f31e40aef44381f64290fbb54d5b2fce3d788c8e81a2d4db4e370b8507c3")
    r=r.replace('type_of% @OMA.S_oeis_a303462.main','OMA.S_oeis_a303462.Target')
    stage("OMAReductions/R_oeis_a303462_R1",r)
    for name, digest in [
        ("oeis-a303462.R1.H2.R2", "23703e42ace473f916d1d2cac92d8373e9706095a40133aeb05b93dd97ba4799"),
        ("oeis-a303462.R1.H2.R2.H2.R1", "d36082acaad80324ec58ec3a74c6b356c5141ef08bd46a776c402ea14d24a2a9")
    ]:
        text=get(oma+"reductions/"+name+".lean",digest)
        stage("OMAReductions/R_"+name.replace("-","_").replace(".","_"),text)
if __name__=="__main__":
    prepare()
