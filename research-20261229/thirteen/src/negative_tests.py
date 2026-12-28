"""Small independent adversarial tests for the certificate readers."""
from replay_fan import *
from replay_cuts import check_row
from replay_map import lines,load
def reject(test,name):
    try:test()
    except (ValueError,IndexError,KeyError) as e:print('REJECT',name,str(e)[:105])
    else:raise ValueError('unexpected acceptance '+name)
def main(stage):
    plan=((bare(2),bare(2),bare(4)),(2,2),7,(-1,-1),True)
    def challenge(data):replay('corrupt',data,(plan,None,None),FanCheck)
    for s in ([],[b'C\n'],[b'S 0 0\n'],[b'S 0 91\n'],[b'S 7 90\n'],[b'S 0 1\r\n'],[b'K\n'],[b'C 2 31 32 4 4 11\n'],[b'C 0 35 32 4 4 11\n'],[b'C 0 9 0 4 0 90000000\n']):
        reject(lambda:challenge(s),'box '+repr(s))
    reject(lambda:required(16,17,1000),'bridge ratio')
    reject(lambda:multichord(8000000,10,7000000,40,5000000,Q,[(50,0)],[(20,0)],4),'chord intercept')
    F=load('rooted13');tags=set()
    for row in lines('proof/removed'+stage+'.tsv'):
        a=row.split('\t');v=int(a[4]);p=F[v];w=a[5:]
        if w[0] in tags:continue
        tags.add(w[0]);check_row(v,p,w)
        for j,bad in ((1,'0,0'),(2,'0000000000'),(-1,'9>0/11/11')):
            y=w[:];y[j]=bad
            reject(lambda:check_row(v,p,y),'tree '+w[0]+' field '+str(j))
    print('PASS malformed covers, projection and tree mutations',len(tags),'rule types')
if __name__=='__main__':main(sys.argv[1])
