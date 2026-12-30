"""Recreate only the external modules used for the reduced form count.

External sources Copyright 2026 Frankie Wang and contributors, Apache-2.0.
The line edits below supply a finite-quotient instance under existing
hypotheses and make polynomial degree arguments explicit in Lean 4.36.
"""
from pathlib import Path
import hashlib,subprocess,sys
bhs,qnf,dest=(Path(x).resolve() for x in sys.argv[1:])
trees={'bhs':(bhs,'a5e0361558db4d74736ca5965c1d8836eb62705e'),
       'qnf':(qnf,'a458ae67e9a10e91355afaebfdd55ecbceebc4bc')}
dest.mkdir(parents=True,exist_ok=False)
for tag,(repo,rev) in trees.items():
    (dest/('LICENSE-'+tag)).write_bytes(subprocess.check_output(['git','-C',str(repo),'show',rev+':LICENSE']))
sources=[
    ('QNFMathlib/RingTheory/DedekindDomain/Ideal.lean', 'e7295e3d04f852424ff599e4e5f1f50550f90e88254b913bbd74c47ff7db85bd', []),
    ('QNFMathlib/RingTheory/Ideal/Span.lean', '07418b110f3db6869e9a305cdfd43a093ba883d9872c413b98b09db415f52ef6', []),
    ('QNFMathlib/RingTheory/Ideal/Norm/AbsNorm.lean', '96aa218a9466404b2108edbc1acad6156b814c6209d40720d7f4ddcd70ef7efd', [(38, 38, 'private theorem finiteQuotientsOfFiniteInt (R : Type*) [CommRing R] [IsDedekindDomain R]\n    [Module.Finite ℤ R] : Ring.HasFiniteQuotients R :=\n  Ring.HasFiniteQuotients.of_module_finite (R := ℤ) R\n\n'), (50, 50, '  have : Ring.HasFiniteQuotients R := finiteQuotientsOfFiniteInt R\n'), (94, 94, '  have : Ring.HasFiniteQuotients R := finiteQuotientsOfFiniteInt R\n')]),
    ('QNFMathlib/Algebra/Squarefree/Basic.lean', '2b762cf32fe0d6a411f1e3f4ec42a28392c6eed1bb8cdfe673854cdd23869eb4', []),
    ('QNFMathlib/Algebra/QuadraticAlgebra/Defs.lean', 'bbbb2e41d77371899f868e3a9b00cc9348d22f73fe28ec2cc00a6cae6371738f', []),
    ('QuadraticNumberFields/Qsqrtd/Basic.lean', '91c3a8e236cab817a929cd1b24efb9fdcf425d37b1e75bf6bdd8f54f8a5cfd48', []),
    ('QuadraticNumberFields/QuadraticField/Basic.lean', '507e1edec5cb87ff8d5c43ade64a64892b6dcc942846306b12dbe8faf8a39ba3', []),
    ('QuadraticNumberFields/ClassGroup/Basic.lean', '52bfd78eee2c7bc70281a65ca9ac4cba0ceeec5fbc5634310cc2533f6b1df627', []),
    ('QNFMathlib/Data/Int/Squarefree.lean', 'ffc877a94a8942261947dc0d70a963418630eada5ab279aca3269a193a1f7b91', []),
    ('QuadraticNumberFields/QuadraticField/Parameters.lean', 'b10bfeed51a55bfec4087b0fdc50c6b758c87740407035e35e5b684d72976469', []),
    ('QuadraticNumberFields/QuadraticField/Classification.lean', 'fb1d0f3e9df041fe8147d829dbc84940ab1fbe224c47bf7bd13e22ac754ca95d', []),
    ('QuadraticNumberFields/QuadraticField/Conj.lean', '8b1378913a39ca31ad3b74f8edc0ba81507bf670dbd3a9c8e3bca5dc801bd1d8', []),
    ('QNFMathlib/RingTheory/Krull.lean', '74e328a0baff54103fd76169a716eb655a0751f60ee1894e054afecdb5c45748', []),
    ('QNFMathlib/RingTheory/DedekindDomain/Basic.lean', 'bea005d54af8bb9eea52ea963d8924945ed6bcc890f16e04a6ad1356e16e5307', []),
    ('QuadraticNumberFields/QuadraticField/Transport.lean', '61d203590aa0f0dc86e8daafdcb072e88ebb6895c66720d845c7189d12e88556', []),
    ('QuadraticNumberFields/Qsqrtd/TotallyRealComplex.lean', 'c538fa83dfc53923deb0695bf6e8f887d348c9f5b5a20326f701130d686e5c35', []),
    ('QNFMathlib/RingTheory/Order/Basic.lean', '328a002b85bfa2560990d49730cb9ae37290b759cf582001b17db944de8c3b36', []),
    ('QNFMathlib/Algebra/QuadraticAlgebra/Conductor.lean', '907c482ffee517bf1af52e0294a77a8f36887919be984cafe5a82ad4a5244a3b', []),
    ('QNFMathlib/Algebra/QuadraticAlgebra/Index.lean', 'd56eeaa6352aa411dc74aae7bbab8ac8f978771252f365e13c52a99aa434e601', []),
    ('QNFMathlib/Algebra/QuadraticAlgebra/Order.lean', 'a34b84bdc53d1f67bf652c316648653711fa8b84c5c5c294d5e78a2cefd3950d', []),
    ('QNFMathlib/NumberTheory/NumberField/Order.lean', 'd8f32bfa136406d26c57b454e652e603727a17cef47a125c06c8b6f3216e45ee', []),
    ('QuadraticNumberFields/QuadraticField/RingOfIntegers.lean', '80775185ff4c73e19555993688579086e8a584f83fef8852394cb4e52af14f94', []),
    ('QuadraticNumberFields/Zsqrtd/Basic.lean', 'bcd08a54a06eaadc5b097ad053597d83ef20966e7f24a9040d7a48cce224094d', []),
    ('QuadraticNumberFields/RingOfIntegers/HalfInt.lean', '7b959c4afa81fd14534fca73794ddd897e5b3e30c97ac9c4b355320d4798fbd4', []),
    ('QuadraticNumberFields/ZOnePlusSqrtdOverTwo/Basic.lean', '0750452e75b3f8f9296bb1a04d10d2f86f8eff750ef1a376b039acc1ed6ab98b', []),
    ('QuadraticNumberFields/RingOfIntegers/CommonInstances.lean', 'f5b7c127d5fc0af0178edda602ff1a945b888956a0da26d3f993aab9020fb7db', []),
    ('QNFMathlib/Data/Int/ModFour.lean', '52047fd47752111cd85e9bcefa4d4e3cc3ccd8d867d674e32c7dcdc748bfb249', []),
    ('QuadraticNumberFields/RingOfIntegers/ModFour.lean', '63c06812c4b3f966dad67bb6760e982ecb7a7eee4ec50c07af6b18a9ea4016a8', []),
    ('QuadraticNumberFields/Qsqrtd/TraceNorm.lean', 'ec6e11895056c25c7280156410a3a8f7d1b960fb4821ff866def519843da4c17', []),
    ('QuadraticNumberFields/RingOfIntegers/Integrality.lean', '37303eca71c36c2b3a56b872078c01408697bf07104c4371875a8a99c663e67f', []),
    ('QuadraticNumberFields/RingOfIntegers/Classification.lean', '1e6de9042686d2935420ac917ba3d946f63373ad7952dbd436842354aa876fca', []),
    ('QuadraticNumberFields/RingOfIntegers/Basis.lean', '3109629548a7891d56b3d8f35c2d709579637c79c149f73e1bcbe0955f00a13b', []),
    ('QuadraticNumberFields/RingOfIntegers/Discriminant.lean', '1804b0a08e5974cfbb1492a22fe9b1b415601f816d07f6169f6063e54e408b56', []),
    ('QNFMathlib/FieldTheory/Galois/Basic.lean', '4cfcd1016e5dcd1fe704631fd6c00fa829c5d772ca04cccce4a8935a8916819b', []),
    ('QNFMathlib/NumberTheory/RamificationInertia/Galois.lean', '8cc681be081718c8a02b7f3ecde5737438fb3913dc2acb678a4e6857c2ee0996', []),
    ('QuadraticNumberFields/Splitting/Defs.lean', 'a1ee9f12d783fa48177cfccff5748890b7df90eee6acb2e0db8d3162a519d154', []),
    ('QuadraticNumberFields/Splitting/Factorization.lean', 'b6582002c639748445a76bf2f41a4374499a8cbd11e8a99949dc423c5df5ee90', []),
    ('QuadraticNumberFields/Splitting/Qsqrtd/Monogenic.lean', '826c2e8d06e4386a92de196d1d24b1bb27dad99b0edb2952a4196c0f9a963987', []),
    ('QuadraticNumberFields/ClassGroup/Minkowski.lean', 'bde4ef3a6ee64e5345734fa8f2e819f97d6139209d386ac183ab532b4d5e18ef', []),
    ('QuadraticNumberFields/Splitting/Qsqrtd/KummerDedekind.lean', '0ab7d2c7cc2c2767c89a239f4bd48cdc1a44cac0b8e89500d4b2f1e342b72043', []),
    ('QuadraticNumberFields/Splitting/MinpolyMod.lean', 'e436c9e77e8e608e7b259b52291503bee9f3bf5d71d1655e10af52c850f14ddb', [(65, 66, '    exact Splits.of_natDegree_eq_two (natDegree_X_pow_sub_C _) hev\n'), (72, 74, '      (natDegree_X_pow_sub_C a).ge\n      ((natDegree_X_pow_sub_C a).le.trans (by norm_num))]\n')]),
    ('QuadraticNumberFields/Splitting/Qsqrtd/OddPrime.lean', 'b279444321187114ee4e406126f842695592b35cffe670040f13deb3cfade6c2', [(162, 163, '    · exact natDegree_X_pow_sub_C _\n')]),
    ('QuadraticNumberFields/Splitting/Qsqrtd/Two.lean', 'e9f13e1cffc98cde878cc2283036c213d8af33bce9a6ccad92dfe019198591f1', []),
    ('QuadraticNumberFields/Splitting/Qsqrtd/Classification.lean', '91853950b77e52bc3cf3e539e76eecd2332af64ea46bc51ae760a698361bb49f', []),
    ('BakerHeegnerStark/ClassNumberOne/KnownCases.lean', '488d4b63966f8b7c6cb2fd5bcda726ecdcff3d15d2dc9a99a6b68f0760fbec66', []),
    ('BakerHeegnerStark/Statement.lean', '8c40a82c9141e6bf7c5bfe0752ce8a79c1f951185c7625141af2f3195214bbd2', []),
    ('BinaryQuadraticForms/Core/Basic.lean', '741cd48b3c1c41fdb3fa9571b10a23836a3c2b2817add6ac08f460c95e3af9c9', []),
    ('BinaryQuadraticForms/Core/Action.lean', '602b3738964da0da6fa104901fb94ccaa9dfa7459edc6cabad183c2d77079217', []),
    ('BinaryQuadraticForms/Core/Class.lean', '777358c9e6951132c70dce4153792cba7c9b643d6db2291094b63a115c330696', []),
    ('BinaryQuadraticForms/Core/Reduction.lean', 'abc6ca6d3505c2b1f27e3315d2c2f05f2c16fc364873fe43ad8f5ac4c946d4ee', []),
    ('BinaryQuadraticForms/Core/UpperHalfPlane.lean', '42cbda15cadd9154eda88732852f08a1aa067368b3042a2ad1acac3a20753c15', []),
    ('BinaryQuadraticForms/Core/ReducedUniqueness.lean', '65007727cf04fcb26630c0dc9976a0b2f2954d62e5cdd9cf98a5df555a5f218f', []),
    ('BinaryQuadraticForms/Core/ClassReduced.lean', 'ed237a390695e0b1ea6c30eb3794748f650eb8b03fe74b310d283cdd69908cf0', []),
    ('BinaryQuadraticForms/Core/Enumeration.lean', '87fde50c72a615e62651afc266d2cb9da641176f1945b796bb6b3cddb8328c8b', []),
    ('BinaryQuadraticForms/Cox/IdealRelation.lean', 'ddbccbd78fa8ff7169d4c2db23b078095a475097decabdb0f413df4a644c0364', []),
    ('QNFMathlib/Data/Int/Parity.lean', '5f624f0b108112e1a25369aec896c989dd81b0e214286143fe4b02a96cbe17f0', []),
    ('FormClassGroup/Cox/Bridge.lean', 'dea3abec0ec8963bc2dc6454432a5981d2a1d221a0ccae63c091c44085276f6f', []),
    ('QNFMathlib/Algebra/QuadraticAlgebra/Basic.lean', '694c7166be6ef451f5063fd672142442b96844aa9cc1238b64e57fe5fd3542c1', []),
    ('QuadraticNumberFields/RingOfIntegers/Norm.lean', '89568dff345767be3796343d3f65c8e11d5e8146a6fccede1d19fbf453180f1a', []),
    ('FormClassGroup/Cox/Inverse.lean', '0169d2a16ecc8992eca4d871bb6e7b8172264abb0b7f2f0c67274c83aa43977f', []),
    ('FormClassGroup/Cox/NormFormBasisChange.lean', '53e2d8568e5c375362f18e8e94bf8e41f9588c3a11b63421f24da7876a4471ab', []),
    ('FormClassGroup/Cox/LeftInverse.lean', '4b316d08975102a8a8c6d5b07b301e7a504b4364fd06892cb37a466fc777ddc9', []),
    ('FormClassGroup/Cox/LeftInverseEqOne.lean', '31e1e64fb221447a23ff83b7c618708fc81134b66419ad8ff6608c7b14f30c55', []),
    ('FormClassGroup/Cox/RightInverse.lean', '79cb214b7851408ce43446319b722c5ebefafced1277f56ffb546dc24f5e80cd', []),
    ('FormClassGroup/Cox/Equivalence.lean', '66f60368eebf93ee822b17d0e17a9386b803a5518418befa831badd6c40050fc', []),
    ('FormClassGroup/ClassGroup/ClassNumber.lean', '4fc69288b0641cb8c8374973a372094ed85e9209260ee25c6020d3979d188814', []),
]
for f,digest,edits in sources:
    repo,rev=trees['bhs' if f.startswith('BakerHeegnerStark/') else 'qnf']
    lines=subprocess.check_output(['git','-C',str(repo),'show',rev+':'+f]).decode().splitlines(keepends=True)
    for i,j,replacement in reversed(edits):
        lines[i:j]=[replacement]
    data=''.join(lines).encode()
    if hashlib.sha256(data).hexdigest()!=digest:raise RuntimeError(f)
    path=dest/f
    path.parent.mkdir(exist_ok=True,parents=True)
    path.write_bytes(data)
(dest/'count-files.sha256').write_text(''.join(digest+'  '+f+'\n' for f,digest,_ in sources))
print(len(sources),'modules prepared')
