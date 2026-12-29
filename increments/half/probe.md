# Recoverable transcripts with equal charges and different connectivity counts

Liuning Peng (Magicalliuning), with OpenAI Codex assistance. The diagnostic compares equality patterns of observations, using the actual [OpenAI Protocol definitions](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/Protocol.lean). See [source and license](NOTICE-OpenAI.md). No arithmetic cohomology theorem or entropy inequality is assumed or contradicted.

## An exact failure at half

Begin with the seven-vertex example in [Philip Weiss's question](https://mathoverflow.net/questions/516850). A previous formalization of the positive example is [lean4human, WeissPrismSpanning](https://github.com/lean4human/L4H-20261226-062317-BEA9-WeissPrismSpanning/pull/3). Here we give separate certificates for a pair of graphs on the same numbered vertices.

* Core on 0,…,4 with edges 01, 03, 04, 23, 24, 34.
* First graph with extra neighborhoods 5→{0,1,2,4} and 6→{1,2,3}.
* Second graph with 5→{1,2,3,4} and 6→{0,1,2}.

The switch preserves each labeled degree. The graphs both have 8192 spanning states. Their connected counts are **4096 and 4068**. [PrismCounts](PrismCounts.lean) checks root-component tables in the Lean kernel. [PrismView](PrismView.lean) identifies the construction and proves that only the first graph satisfies the exact half condition.

For each r sum, over all r-subsets of the seven vertices, the number of spanning states isolating all members of the subset. The sums agree at r=1,2 and differ at r=3 by [PrismMoments](PrismMoments.lean). This is agreement of aggregates, with no assertion of equality for each labeled pair.

## What the protocol observes

Each state of a graph is equally likely. Output the non-isolation bits of the added vertices in order, then output the whole spanning state. The transcript is injective. The two graphs have the same complete joint law for the initial bits. The last message makes recovery possible and need not agree literally across graphs.

For any fixed core and any list of extra independent vertices, keeping their individual degrees fixed permits a bijection of the spanning states preserving their entire bit vector. [MaskLaw](MaskLaw.lean) proves the product law for every pattern of zeros and ones, then matches the corresponding finite fibers. Under this bijection, equality of every message between any two inputs is preserved. Consequently all prefix masses agree, and [MaskEntropy](MaskEntropy.lean) proves equality at each position of Protocol.charge including the final disclosure. The application concerns the numerical charge data of the specified transcripts, with no assertion of a particular prediction structure.

[PatternFamily](PatternFamily.lean) gives an unbounded version. At every K ≥ 2, the [even-residue construction](even.md) realizes all even residues modulo 2^K at the same order and edge count, with the same law for the entire vector of new-vertex bits and the same charges. This does not claim an unbounded sequence hitting half.

[Author verification](probe-verification.txt) and [replay instructions](README.md#reproduction). The module list for this check is

    Core Assembly Prune EdgeBundle PartitionColors ColorResidue ColorBudget FactorCost FirstBit StarExtension StarWeights StarFormula StarPacking Multipartite WideResidue FanDesign FreeDigits OddSupport CompareParts RepeatedTests ThreeWeights AllWords EvenResidues FairStates CliqueEstimate IndependentStars DyadicTune StarProbability Root OpenProtocol MaskLaw MaskEntropy PrismCounts PrismView PrismMoments PatternFamily
