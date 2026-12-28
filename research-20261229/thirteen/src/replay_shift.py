from replay_mixed import *
Z44=((44,0,1024,74),)
need(100*hi(44*D)<74*Q,"angle transfer to intermediate vertex")
def shifted(t):
    return max(cap(2,t),up(100*cap(0,t+44*D),74))
def execute(tok):
    if tok=='m002':
        cfg=(((shifted,bare(1),bare(4)),(1,2),6,(-1,1),True),None,None)
    elif tok=='f002_0':
        cfg=(((bare(0),bare(2),bare(4)),(2,3),6,(0,-1),True),None,holding(Z44))
    else:raise ValueError(tok)
    with open('proof/'+tok+'.cert','rb') as f:replay(tok,f,cfg,SplitCheck)
if __name__=='__main__':
    for tok in sys.argv[1:]:execute(tok)
