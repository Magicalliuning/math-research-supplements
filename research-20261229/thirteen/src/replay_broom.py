from replay_fan import *
def verify_broom(token):
    j=int(token[-1])
    a,b,v=BANDS[j]
    if token=='k88_'+str(j):
        plan=((band_profile(0,v),bare(3),bare(4)),(2,2),7,(0,-1),True)
    else:raise ValueError(token)
    with open('proof/'+token+'.cert','rb') as f:replay(token,f,(plan,(0,a,b),None),FanCheck)
if __name__=='__main__':
    for token in sys.argv[1:]:verify_broom(token)
