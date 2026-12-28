from replay_radius7 import *
def test():
    raw=Path('proof/radius7.cert').read_bytes()
    for kind,body,u in (('truncated',raw[:-1],LEVEL),('extra',raw+b'3\n',LEVEL),
                        ('empty domain',b'3\n',LEVEL),('larger loss',raw,100000)):
        try:robust(body,u)
        except ValueError as err:print('REJECT',kind,str(err))
        else:raise ValueError('invalid radial proof accepted')
    print('PASS radius7 mutation tests')
if __name__=='__main__':test()
