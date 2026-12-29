from pathlib import Path
src=Path(__file__).parent
s=(src/'cluster.py').read_text().replace('def pairs_triples(n):','def region(n, forbid, title):').replace('prize=0\n            for i,s in zip(L,ss):','prize=0\n            for i,s in zip(L,ss):').replace('prize+=w[i]*rs[s]', 'prize+=w[i]*rs[s] - (1000000 if s in forbid.get(i,[]) else 0)').replace('data=dict(n=n,sites=', 'data=dict(n=n,forbid=forbid,sites=').replace("f'cluster{n}.json'", "f'{title}.json'")
exec(s.split("if __name__=='__main__':")[0])
if __name__=='__main__':
 for i in [60,72]:
    region(9,{i:[14]},f'Off{i}')
 region(9,{80:[13,14]},'Inner80')
