# A nine-slot counterexample to Anderson–Weber asymptotic optimality

[简体中文](proof.zh-CN.md) · [Repository and replay instructions](../README.md)

## Theorem and model

Let $`R_N`$ be the infimum of the expected number of visits to rendezvous on the complete graph with $`N`$ locations. The players' local labels differ by a uniform permutation $`\pi`$ sampled once. They use the same distribution over private visit sequences, sampled independently of each other and of $`\pi`$. A meeting occurs at the first visit $`t\ge1`$ at which $`X_t=\pi(Y_t)`$. A strategy in Lean is a consistent family of finite prefix laws. Its cost is the sum of survival probabilities over all prefix lengths; the infimum runs over all such strategies. Lean's index $`n`$ corresponds to $`N=n+2`$. [Game definitions](../Target.lean)

The nine-slot strategy below gives

```math
\limsup_{N\to\infty}\frac{R_N}{N}\le\frac{A_*}{1-B_*}<0.82874<0.82888<c_{\mathrm{AW}}.
```

Here $`A_*\approx0.8126698075957277`$, $`B_*\approx0.0193893298678966`$, and $`A_* /(1-B_*)\approx0.8287384915832586`$. For every $`N\ge 5{,}000{,}002`$ the proof also gives $`R_N/N\le0.82888`$. The strict comparisons use rational bounds. [Full-sequence and finite-size theorems](../CellAllSizes.lean) · [Exact arithmetic](../CellArithmetic.lean)

Anderson and Weber's 1990 paper states the asymptotic optimality conjecture as conjecture (4) on p. 851. Dani, Hayes, Moore, and Russell study the fixed-horizon success probability and a lower bound on the expected time. Cembrano, Fischer, and Klimm prove a strict improvement over Anderson–Weber for every finite $`N\ge4`$. Section 5 of their November 2026 revision explains that their improvement vanishes asymptotically and lists the conjecture as open. [Anderson and Weber](https://www.statslab.cam.ac.uk/~rrw1/publications/Anderson%20-%20Weber%201990%20The%20rendezvous%20problem%20on%20discrete%20locations.pdf#page=13) · [Dani et al.](https://arxiv.org/abs/1609.01582) · [Cembrano et al., Section 5](https://arxiv.org/html/2604.02058v3#S5)

## The private nine-slot strategy

Write $`N=3L+1+r`$ with $`r\in\{0,1,2\}`$. In one period, each player independently draws a uniform private relabeling of the $`N`$ locations, takes one home and three disjoint groups of $`L`$ locations, and sets aside the remaining $`r`$ labels. They independently draw a nine-slot word from the following distribution. A zero means stay home for $`L`$ visits. A positive digit means visit its group in a fresh independent uniform order. The home and group assignments are fixed for all nine slots in the period. [Route and weights](../CellWitness.lean) · [Private schedule construction](../GroupedTourRoute.lean)

| Word | Weight numerator (denominator 10,000) |
| --- | ---: |
| `000000000` | 148 |
| `000000123` | 451 |
| `000123000` | 424 |
| `000123321` | 1416 |
| `120003002` | 153 |
| `123000000` | 380 |
| `123000123` | 1373 |
| `123123000` | 1399 |
| `123123132` | 1441 |
| `123213213` | 1385 |
| `123213312` | 1430 |

Set $`K=9L`$ and let $`S_h`$ denote the probability of no meeting in the first $`h`$ visits of a period. Let $`B=S_K`$ and $`A=N^{-1}\sum_{h=0}^{K-1}S_h`$. Even conditional on the fixed physical label difference $`\pi`$, if the private relabelings in a period are $`\sigma`$ and $`\tau`$, then the induced difference $`\sigma^{-1}\pi\tau`$ is uniform. Across periods these induced differences and the private route draws are independent conditional on $`\pi`$, with the same distribution for every $`\pi`$. Thus the survival probability after $`mK+h`$ visits is $`B^m S_h`$ for $`0\le h<K`$. Summing gives the exact cost $`A/(1-B)`$ when $`B<1`$. This construction supplies a consistent family of prefix laws in the fixed-label game. [Infinite prefix law](../CampaignEmbed.lean) · [Exact survival and expected cost](../CampaignRenewal.lean)

## Bound for one period

First let $`M=3L+1`$ and fix the two words. At the first $`k`$ visits of slot $`j`$, write $`x=k/L`$. Let $`u`$ and $`v`$ be the counts of groups on each side that have yet to be toured in a previous slot against the other side's home. Let $`\rho,\rho'\in\{0,1\}`$ indicate the first mixed tour of a new group on the corresponding side. Let $`s`$ be the number of completed double-tour slots and $`b`$ the indicator that the current slot is a double tour. The comparison profile is

```math
f_j(x)=\frac{(u-\rho x)(v-\rho'x)}9\exp\left(-\frac{s+bx}3\right).
```

Use the same formula at the endpoint with the full counts and $`x=0`$. The finite inequality in Lean is $`S_{jL+k}\le f_j(k/L)+173/M`$ for the fixed word pair, with independent group orders averaged. Its proof uses the following counts. [Pair bound](../GroupedTourPairs.lean) · [Profile and integral](../CellProfile.lean)

1. For concrete routes the prefix survives exactly when the relative permutation avoids every visited pair $`(X_i,Y_i)`$. The mixed-slot constraints form a row and column through the two homes. For distinct physical homes, the two coordinates $`\pi(0)`$ and $`\pi^{-1}(0)`$ are independently uniform among the $`M-1`$ non-home labels because each admissible pair has $`(M-2)!`$ completions. The mixed tours have covered exactly $`(3-u)L+\rho k`$ and $`(3-v)L+\rho'k`$ locations on the corresponding sides. The joint probability of passing these constraints with distinct homes is therefore $`(M-1) (u-\rho x)(v-\rho'x)/(9M)`$. The equal-home event has probability $`1/M`$. [Forbidden pairs](../GroupedTourPrefix.lean) · [Coverage](../GroupedTourStars.lean) · [Permutation count](../GroupedTourBoard.lean)
2. Each double-tour slot uses any row or column at most once. The union of the double-tour pairs has maximum row and column degrees nine. Two distinct visits in different slots can generate the same pair only when each player repeats their respective visit label in two independent group orders, with joint probability at most $`1/L^2`$. Thus the expected count of repeated attempts is bounded uniformly (a direct bound is $`(9L)^2/L^2=81`$). The actual board uses the union of the pairs. [Repeated pairs](../GroupedTourCollision.lean)
3. After the two home coordinates have been exposed, the residual permutation is uniform on $`M-2`$ labels and revealing its two rows and columns discards at most 36 double-tour edges. For a board on $`J\ge2`$ labels with maximum row and column degrees $`D`$ and $`q`$ edges, the finite Poisson error of avoidance against $`e^{-q/J}`$ is at most $`(1+2D)/J+q/(J(J-1))`$. Applying this on the residual board and accounting for deletion, repeated pairs, and the equal-home event gives the upper bound with $`170/M`$ against the exact mixed gate times $`\exp(-(sL+bk)/M)`$. Replacing the gate by the product in $`f_j`$ and using $`M=3L+1`$ increases the coefficient to 173. [Conditional sparse estimate](../GroupedTourBoard.lean) · [Averaged finite estimate](../GroupedTourMeanBound.lean) · [Conversion to the slot clock](../GroupedTourClock.lean)

For $`r\le2`$, add labels one at a time without using them in the period's route. A uniform permutation after one addition decomposes into a uniform permutation on the old labels and one independent uniform marker on the enlarged label set. For a fixed old permutation that had a meeting, the new permutation can erase it only if the marker is the image at that meeting. The extra survival probability is at most $`1/(M+1)`$ for the first addition, and the successive losses sum to at most $`r/M`$. Each prefix is therefore bounded by the profile plus $`175/M`$ for every residue class. [Permutation extension](../PaddingCampaign.lean)

## Integrating the profile

Average $`f_j`$ over the pair of independently drawn words. Set $`z=e^{-1/3}`$. Each slot contributes one third of its profile integral on $`[0,1]`$ to $`A_*`$. At the full endpoint this same averaged profile yields $`B_*`$. For instance a double-tour slot contributes $`uvz^s(1-z)/9`$ to $`A_*`$, and a fresh mixed tour on the first side contributes $`(2u-1)vz^s/54`$. The coefficient tables in Lean are verified by finite kernel computation over all word pairs. [Coefficient check](../CellWitness.lean) · [Integration](../CellProfile.lean)

Summing the finite prefix estimates and comparing each nonincreasing profile's left Riemann sum with its integral costs at most 9 before dividing by the number of locations. The sum of the added prefix errors is at most $`9L\cdot175/M\le525`$. Thus for every $`L\ge1000`$ and each $`r\le2`$ the normalized cost is bounded by

```math
\frac{A_*+534/M}{1-(B_*+175/M)}.
```

The denominator is positive. This gives the full-sequence upper bound when $`L\to\infty`$. To check strictness, Lean encloses $`z`$ between $`0.71653130`$ and $`0.71653132`$, uses the sign of each coefficient, and obtains $`A_*\le0.8126699`$ and $`B_*\le0.0193894`$. These imply $`A_* /(1-B_*)<0.82874`$. [Finite and limiting bounds](../CellAllSizes.lean) · [Rational certificates](../CellArithmetic.lean)

## The classical comparison

After the initial visit fails, the original Anderson–Weber policy uses the last visited location as the player's home for the next round. The homes are distinct at every surviving round boundary. A round has $`m=N-1`$ visits and each player stays home with probability $`p`$ or tours all non-home locations in a uniform random order with probability $`1-p`$. [Original strategy, Section 2](https://www.statslab.cam.ac.uk/~rrw1/publications/Anderson%20-%20Weber%201990%20The%20rendezvous%20problem%20on%20discrete%20locations.pdf#page=4) Both stay with probability $`p^2`$, producing unit normalized area and terminal survival one. Exactly one stays with probability $`2p(1-p)`$, giving a uniformly distributed meeting index in $`\{1,\ldots,m\}`$ and terminal survival zero.

When both tour, their sets overlap in $`m-1`$ physical locations. For the number $`Z_k`$ of matches in the first $`k`$ visits, the factorial moment of order $`a`$ is $`(k)_a(m-1)_a/(m)_a^2`$ for $`0\le a\le m`$. This follows by choosing ordered distinct visit indices and ordered distinct common locations. If $`k/m\to t`$, this moment tends to $`t^a`$ and is bounded above by one. Inclusion–exclusion, truncated at consecutive even and odd orders, sandwiches $`\Pr(Z_k=0)`$ with a gap at most $`1/(a+1)!`$. This yields $`e^{-t}`$ in the limit, uniformly in $`k`$ by subsequence compactness. It follows that the double-tour normalized area tends to $`1-e^{-1}`$ and its endpoint survival to $`e^{-1}`$.

Conditional on the history through any surviving round boundary and on the label permutation, the two homes are distinct. The distribution of the next round's meeting time depends only on $`N`$ and $`p`$, by the counts above. This gives the same renewal law when homes change after each round and when a fixed-home variant is used. The renewal ratio tends to

```math
q(p)=\frac{p^2+p(1-p)+(1-p)^2(1-e^{-1})}{1-p^2-(1-p)^2 e^{-1}}.
```

The three possible round types give polynomials in $`p`$ with convergent coefficients for area and terminal survival. The convergence of the ratio is uniform on each $`0\le p\le1-\varepsilon`$, where the denominator stays positive. The finite ratio is bounded below by $`p^2/(1-p^2)`$ when normalized by $`m`$, because a double stay contributes the whole round and prevents meeting. Taking $`p=0`$ gives finite normalized costs tending to one, so the optimizing probabilities stay uniformly away from one for large $`N`$. This justifies taking the infimum of $`q(p)`$, even if the chosen probability depends on $`N`$. If $`t_N`$ is the expected number of remaining visits conditional on surviving the initial visit, the original cost is $`1+(1-1/N)t_N`$. Thus normalizing the original cost by $`N`$ gives the same limit as $`t_N/m`$. For an initial-visit convention with distinct starting locations imposed, the nine-slot players can ignore those locations and independently relabel before their first move, with at most a one-visit change in counting. [Classical model and conventions](https://arxiv.org/html/2604.02058v3#S2.SS1)

Put $`d=e^{-1}`$ and $`c=(d+\sqrt{d^2-4d+3})/2`$. Write $`t=1-p`$. Subtracting $`c`$ times the denominator of $`q(p)`$ from its numerator gives $`[1-(c+1/2)t]^2`$, by $`c^2-dc+d-3/4=0`$. The denominator is positive for $`p\in[0,1)`$ and the square vanishes at $`t=1/(c+1/2)\in(0,1)`$. Therefore $`c_{\mathrm{AW}}=c`$. Lean proves the same minimum for `awConstant` and checks $`0.82888<c_{\mathrm{AW}}`$. [Classical optimization](../ClassicalPair.lean) · [Strict certificate](../CellArithmetic.lean) · [Axiom audit](../Audit.lean)

### Lean bridge from physical rounds

In `ClassicalFiniteBridge.lean`, each of two independent uniform permutations supplies its first entry as the home. A tour then uses the remaining entries in order. A wait repeats the first entry. For every prefix the equivalence in `prefix_physical` changes the two uniform permutations to one uniform relative permutation. The exact initial miss probability is $`g_N=1-1/N`$. If $`J_k`$ is the joint probability of missing the initial visit and the next $`k`$ visits, `joint_formula` computes $`J_k`$ by the three role cases and the true finite permutation count. The conditional one-round survival at prefix $`k`$ is $`J_k/g_N`$. [Physical finite rounds](../ClassicalFiniteBridge.lean)

The checked cost is the sum of those conditional prefix probabilities, divided by $`N`$ and by the conditional probability of success at the round endpoint. `cost_eq_geometric_sum` proves the exact geometric sum for that renewal law whenever the endpoint survival is in $`[0,1)`$. A two-sided sparse-board estimate and a grid sum comparison give the fixed-$`p`$ limit in `finite_cost_tendsto`. The checked theorem `classical_probability_limit` restores the initial visit and evaluates the limit at the minimizing probability of $`q(p)`$, giving `awConstant`. The induction over histories with changing homes is the mathematical argument above. [Conditional renewal ratio and limiting theorem](../ClassicalFiniteBridge.lean) · [Axiom audit](../Audit.lean)

### Optimizing the waiting probability at each size

Let $`V_N`$ be the infimum over $`0\le p<1`$ of the normalized classical cost, including the initial visit. Lean proves

```math
|V_N-c_{\mathrm{AW}}|\le \frac{129}{N}\qquad(N\ge 50).
```

Write $`A_N(p)`$ for the sum of the joint prefix probabilities $`J_k`$ divided by $`N`$, and $`D_N(p)=g_N-J_{N-1}`$ for the joint probability of surviving the opening visit and meeting during the round. The finite estimates compare these two polynomials with the numerator and denominator of $`q(p)`$, with respective errors at most $`10/N`$ and $`6/N`$, uniformly in $`p`$. For $`p\le3/4`$, $`D_N(p)\ge 1/8`$, so the conditional cost is bounded below by $`c_{\mathrm{AW}}-128/N`$. At the limiting minimizing probability it is also bounded above by $`c_{\mathrm{AW}}+128/N`$. For higher waiting probabilities, both players waiting already contributes enough to put the cost above $`c_{\mathrm{AW}}`$. Accounting for the opening visit gives the stated two-sided bound. The proof includes $`p=0`$ and establishes that the conditional round endpoint survival lies in $`[0,1)`$ throughout the optimization domain for these sizes. At $`p=1`$, both players stay forever if they miss on the opening visit. The link from the physical history with changing homes to the renewal law is the argument given above. [Uniform error and convergent renewal theorem](../ClassicalOptimize.lean)
