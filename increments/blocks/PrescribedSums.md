# Prescribed sums — finite closure argument

The one-layer implication in ChenStep.lean reduces the c ≤ n branch of Denewade 2.27 to Chen–Fu–Wang–Zhou, Taiwanese J. Math. 9(4), Theorem 1.1 (2005), DOI 10.11650/twjm/1500407887. The following is a rederivation toward a Lean proof. See Slots, Route, Response, Demands. All indices in the two streams start at zero.

Write N for the largest available integer. Reserve one positive demand for the leftover elements. Remove demands exactly N by giving them the singleton N and reducing N. It suffices to realize k specified demands all > N, of total weight < T_N, where T_N=N(N+1)/2. If all demands are large, reserve one of them for the leftover as well. Put D=N−k. Then k<D, and the central sum is 2D+1. For each position x on the first side use label D−x and for each position y on the second use label D+1+y. A forward displacement u produces y=x+u and sum 2D+1+u. A reverse displacement v>0 produces x=y+v and sum 2D+1−v. A real pair must have x<D and y<k. Larger y labels are handled as new demands.

Start with A, the bag of k demands. For each finite V of virtual indices ≥k use requests A plus one D+1+i for every i∈V. Sort signed displacements separately and use the simultaneous matching. Its forward endpoints S give W(V)={y∈S | y≥k}. The comparison theorem implies W is monotone for tail domination (number of entries at or above every threshold).

Look for a maximal V dominated by W(V) with |V|≤D−k−1. For a uniform finite universe one may bound all virtual labels by the largest initial demand. Indeed forward endpoints have origin x<a+b=k+|V|<D, hence D+1+y is strictly below the demand which generated it. Maximize the sum of the entries plus the cardinality. Tail domination makes that quantity strictly increasing for distinct sets. If W has more elements than the bound, truncate it to the largest D−k−1 elements, retaining domination. The truncation is again dominated by its image. Consequently a maximal V must be fixed unless |V|=D−k−1 and |W|>|V|.

At any postfixed V, all reverse starts are real. Their number b satisfies b+|S∩[0,k)|=k+|V|−|W|≤k. Their offsets v are ≤D−k. Thus x<D for every reverse edge too. In the exceptional overflow case the inequality is strict, so x<D−1 on both sorts of edges. Exactly D−1 distinct x positions use all labels 2..D. On the second side, |W|−|V| real labels are omitted, each ≤N. The extra virtual labels produced by W are worth at least N+1 each by tail domination. Comparing the weight of all requests and all assigned labels gives weight(A) ≥ T_N−1+|W|−|V|, contradicting strict inequality.

At a fixed point all k real second-side labels are present. The input and output share exactly the same virtual multiset. Eliminate each virtual label v by substituting the group of sum v into the different group containing v. Groups remain positive with at least two elements, so they cannot contain their own sum. The unused first-side labels realize the reserved demand by total weight. Zero demands in the Lean definition designate empty groups.

## Formal scope

Liuning Peng with OpenAI Codex, 29 December 2026. [Fixed.lean](Fixed.lean) proves existence of a fixed set and exact coverage of the real upper labels. The last substitution argument above is a mathematical description of the following step. It is outside the scope of the fixed-set theorem. See also the [prefix comparison](response.md).

Use Lean 4.33.1 and Mathlib. Compile Slots, Route, Response, Demands, Virtual, Closure, Positions, Fixed and FixedCheck in order. [Clean replay](fixed-verification.txt).
