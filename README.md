# quaternion-complexity

This repository determines, with complete Lean proofs, the least number of multiplications and additions needed to multiply two quaternions, and answers the same question for the other basic quaternion operations. Counting multiplications alone, with additions free, the least number is the tensor rank ([Bürgisser, Clausen, and Shokrollahi](https://doi.org/10.1007/978-3-662-03338-8), Chapter 14), and for multiplication its value is classical: [Howell and Lafon](https://hdl.handle.net/1813/6458) gave an algorithm with eight multiplications and proved that eight are necessary over noncommutative coefficient rings, and [de Groote](https://doi.org/10.1016/0304-3975(78)90045-2) (Proposition 1.7) proved that eight are necessary over the real numbers. This repository formalizes that lower bound over every field in which −1 is not a sum of two squares, determines the rank over the remaining fields of characteristic other than two, and goes on to count additions as well, in a model of division-free circuits whose additions may also double or halve a value. All of the following results are presented with complete Lean proofs:

- Over every ordered field the tensor ranks are 8 for multiplication, 5 for the cross product, 3 for the dot product of pure quaternions, 6 for the product of pure quaternions, 5 for the commutator and 4 for the dot product of arbitrary quaternions. The last five ranks are also classified over every field.
- Over every field of characteristic other than two, the tensor rank of quaternion multiplication is 7 when −1 is a sum of two squares, as over ℂ and every finite field, and 8 otherwise.
- Over every ordered field, the tensor rank of the quaternionic inner product of n pairs lies between 7n and 8n.
- Over every field of characteristic zero, the pairs of products and additions with which a circuit can multiply two quaternions have the Pareto front (8,25), (9,23), (10,21), (11,19), (12,16), (15,15), and (16,12), so 28 operations in total are necessary and sufficient.
- The least number of additions is determined at every exact number of products, and so is the cheapest computation for any positive prices of a product and an addition.
- Conjugation, addition, the squared norm, the dot products in dimensions three and four, squaring, the cross product, the commutator, the product of two pure quaternions, and the rotation matrices of unit and of arbitrary quaternions have exact Pareto fronts as well.
- In circuits that may also divide, inverting a real quaternion takes exactly 11 operations, and the sandwich product q v q̄ of a quaternion with a pure quaternion takes between 9 and 36.

## Main results

Write `ℍ[F]` for Mathlib's quaternions over a field F. A decomposition of length n of quaternion multiplication consists of linear forms a_1, ..., a_n and b_1, ..., b_n on `ℍ[F]` and quaternions c_1, ..., c_n such that

    x y = a_1(x) b_1(y) c_1 + ... + a_n(x) b_n(y) c_n     for all x and y in ℍ[F],

and the tensor rank of quaternion multiplication over F is the least length of a decomposition, as `QuaternionComplexity.HasDecomposition` in [TensorRank.lean](lean/QuaternionComplexity/TensorRank.lean) states.

**Theorem 1** ([`QuaternionComplexity.tensorRanks_real` and `QuaternionComplexity.tensorRanks_ordered`](lean/QuaternionComplexity/TensorRank.lean)). The following ranks hold over the reals and every ordered field, including the rationals. The multiplication statements `tensorRank_real` and `tensorRank_ordered` are also available separately.

| Bilinear map | Tensor rank | Lean theorem |
| :-- | --: | :-- |
| Quaternion multiplication | 8 | `tensorRank_ordered` |
| Cross product of pure quaternions | 5 | `pureCross_tensorRank` |
| Dot product of pure quaternions | 3 | `pureDot_tensorRank` |
| Product of pure quaternions, all four coordinates | 6 | `pureProduct_tensorRank` |
| Commutator | 5 | `quaternionCommutator_tensorRank` |
| Dot product of quaternions | 4 | `quaternionDot_tensorRank` |

[`HasTensorRank F f r`](lean/QuaternionComplexity/TensorRank/Basic.lean) means that `r` is the least length of an unrestricted linear-form decomposition of the bilinear map `f`. [Pure quaternions](lean/QuaternionComplexity/TensorRank/Quaternion.lean) form the kernel of the real coordinate in Mathlib's `ℍ[F]`. Their full product retains both the negative dot product and the cross product. For the commutator the rank is unchanged if both inputs are pure or if the zero real coordinate is discarded.

[`QuaternionComplexity.tensorRanks_field`](lean/QuaternionComplexity/TensorRank.lean) classifies the five maps after multiplication over any field. The dot products and cross product retain the ranks above. The commutator has rank 0 in characteristic two and 5 otherwise. The product of pure inputs has rank 5 exactly when $2\ne0$ and $u^2+v^2=-1$ has a solution in the field. Its rank is 6 otherwise. In particular, `pureProduct_tensorRank_complex` gives rank 5 over ℂ. The [Lean examples](lean/TensorRankExamples.lean) cover the real, rational, complex, and finite field cases.

[`QuaternionComplexity.hamilton_tensorRank_field`](lean/QuaternionComplexity/Split/Front.lean) classifies multiplication itself over every field F in which 2 ≠ 0. When −1 = u² + v² in F, the quaternions are isomorphic to the 2 × 2 matrices, so that Strassen's algorithm gives seven terms, and [`QuaternionComplexity.matrix_two_tensorRank`](lean/QuaternionComplexity/Split/Strassen.lean) shows that 2 × 2 matrix multiplication has rank 7 over every field, following the substitution argument of [Bläser, Christandl, and Zuiddam](https://arxiv.org/abs/1705.09652). Otherwise the sum of four squares is anisotropic, and the argument behind Theorem 1, which uses the order only through this property, gives rank 8.

[`QuaternionComplexity.quaternionInner_tensorRank_ordered`](lean/QuaternionComplexity/Inner/Bounds.lean) bounds the rank of the quaternionic inner product (p, q) ↦ p̄₁q₁ + ⋯ + p̄ₙqₙ between 7n and 8n over every ordered field. The upper bound repeats the eight-term formula, and the lower bound follows Shitov's argument for the 2 × 2 by 2 × m matrix product, as restated by [Yang](https://arxiv.org/abs/2609.14393) (Section 2), after a change of scalars to the algebraic closure.

The second theorem counts additions as well as products. A bilinear circuit computes a linear stage from each of its two inputs, forms each product from one wire of the first stage and one wire of the second, and computes its outputs from the products in a final linear stage, where every stage is built from gates a x + b y whose weights a and b are taken from ±1, ±2, and ±1/2, and each gate counts as one addition. The next section describes the model in full.

**Theorem 2** (`QuaternionComplexity.hamilton_front` in [Hamilton/Front.lean](lean/QuaternionComplexity/Hamilton/Front.lean)). Over every field of characteristic zero, a bilinear circuit with at most p products and at most g additions computes quaternion multiplication exactly when, for one of the pairs (8,25), (9,23), (10,21), (11,19), (12,16), (15,15), and (16,12), p is at least its first entry and g is at least its second.

**Theorem 3** ([`QuaternionComplexity.inverse_11`](lean/QuaternionComplexity/Division/Inverse.lean) and [`QuaternionComplexity.sandwich_total`](lean/QuaternionComplexity/Division/Sandwich.lean)). In the circuits of [Division/Model.lean](lean/QuaternionComplexity/Division/Model.lean), which also divide one wire by another at a cost of one operation and are run on real rational functions, inverting a quaternion takes exactly 11 operations, with four products, three additions, and four divisions, and the sandwich product q v q̄ takes at least 9 and at most 36 operations.

These theorems depend only on the axioms `propext`, `Classical.choice`, and `Quot.sound`. Their upper bounds are explicit decompositions and circuits, which Lean checks on all inputs, and their lower bounds range over every decomposition and every circuit of the model, including circuits with repeated products, unused wires, and cancellations.

## The circuit model

The circuit results count operations in one model of division-free circuits, defined in [Model.lean](lean/QuaternionComplexity/Model.lean). A gate computes a x + b y, where the weights a and b are chosen independently from ±1, ±2, and ±1/2 and x and y may be the same wire, so that a single gate can also double or halve a value, while copying a wire, selecting outputs, and changing signs are free. [Maps.lean](lean/QuaternionComplexity/Maps.lean) fixes the coordinates of each operation in the order 1, i, j, k, and [Coordinates.lean](lean/QuaternionComplexity/Coordinates.lean) proves that these maps agree with Mathlib's quaternions; for multiplication, `QuaternionComplexity.hamilton_iff_mul` restates the circuit condition for circuits run on `ℍ[F]`.

The operations use four kinds of circuit, which differ in what a product may multiply and on which inputs the circuit must be correct:

- `BilinearAt` circuits are the bilinear circuits of Theorem 2. Multiplication, the dot products, the cross product, the commutator, and the product of two pure quaternions use them.
- `GeneralAt` circuits may multiply any two earlier wires, including sums of mixed degree, and their only inputs are the coordinates. Conjugation, addition, the squared norm, squaring, and the rotation matrix of an arbitrary quaternion use them.
- `UnitRotationAt` circuits, in [Rot/Strict.lean](lean/QuaternionComplexity/Rot/Strict.lean), receive the constant 1 as an extra input, require each factor of a product to be affine in the four coordinates, and need to be correct only on unit quaternions. They compute the rotation matrix of a unit quaternion, and `HomRotationAt` circuits, in the same file, compute the rotation matrix of an arbitrary quaternion with the same affine factors.
- `UnitQuadraticAt` circuits, in [Rot/Degree.lean](lean/QuaternionComplexity/Rot/Degree.lean), receive the same constant and need to be correct only on unit quaternions, but require every intermediate polynomial to have degree at most two, and they count a multiplication by a constant as a linear operation rather than a product.

A list of pairs is the Pareto front of an operation, `IsFront` in [Model.lean](lean/QuaternionComplexity/Model.lean), when every listed pair (p, g) is attained by a circuit with p products and g additions, every attainable pair is at least one listed pair in both entries, and no listed pair is at least another in both entries. `IsFront.mem_iff` in [Pareto.lean](lean/QuaternionComplexity/Pareto.lean) proves that the listed pairs are then exactly the Pareto-optimal attainable pairs.

## Fronts of all twelve operations

The following fronts hold over every field of characteristic zero, each in the kind of circuit that the previous section assigns to its operation, and the least total is the least value of p + g on the front.

| Operation | Pareto front (products, additions) | Least total | Lean theorem |
| :-- | :-- | --: | :-- |
| Multiplication | (8,25), (9,23), (10,21), (11,19), (12,16), (15,15), (16,12) | 28 | `hamilton_front` in [Hamilton/Front.lean](lean/QuaternionComplexity/Hamilton/Front.lean) |
| Conjugation | (0,0) | 0 | `conjugation_front` in [Addition.lean](lean/QuaternionComplexity/Addition.lean) |
| Addition | (0,4) | 4 | `addition_front` in [Addition.lean](lean/QuaternionComplexity/Addition.lean) |
| Squared norm | (4,3) | 7 | `normSq_front` in [Norm.lean](lean/QuaternionComplexity/Norm.lean) |
| Dot product in dimension 3 | (3,2) | 5 | `dot3_front` in [Dot.lean](lean/QuaternionComplexity/Dot.lean) |
| Dot product in dimension 4 | (4,3) | 7 | `dot4_front` in [Dot.lean](lean/QuaternionComplexity/Dot.lean) |
| Squaring | (6,5), (7,4) | 11 | `square_front` in [Square/Front.lean](lean/QuaternionComplexity/Square/Front.lean) |
| Cross product | (5,8), (6,3) | 9 | `cross_front` in [Cross/Front.lean](lean/QuaternionComplexity/Cross/Front.lean) |
| Commutator, three imaginary outputs | (5,8), (6,3) | 9 | `commutator_front` in [Cross/Front.lean](lean/QuaternionComplexity/Cross/Front.lean) |
| Product of two pure quaternions | (6,13), (7,11), (8,8), (9,5) | 14 | `imagProduct_front` in [Imag/Front.lean](lean/QuaternionComplexity/Imag/Front.lean) |
| Rotation matrix of a unit quaternion | (9,11), (10,10) | 20 | `unitRotation_front` in [Rot/Front.lean](lean/QuaternionComplexity/Rot/Front.lean), `unitQuadratic_front` in [Rot/Quadratic.lean](lean/QuaternionComplexity/Rot/Quadratic.lean) |
| Rotation matrix of an arbitrary quaternion | (9,15), (10,12) | 22 | `rotation_front` and `homRotation_front` in [Hom/Front.lean](lean/QuaternionComplexity/Hom/Front.lean) |

When a circuit may also contain unused instructions, [Exact.lean](lean/QuaternionComplexity/Exact.lean) and [Rot/Exact.lean](lean/QuaternionComplexity/Rot/Exact.lean) determine every attainable pair of exact counts for the operations after multiplication.

## Multiplication at each number of products

The front of Theorem 2 lists only the Pareto-optimal pairs, but the library also determines the least number of additions at every exact number of products. A product is live when it reaches an output, that is, when its column in the final linear stage is nonzero, and the table gives the least number of additions both when every product must be live and when unused products are allowed. `QuaternionComplexity.hamilton_live_iff` and `QuaternionComplexity.hamilton_exact` in [Hamilton/Counts.lean](lean/QuaternionComplexity/Hamilton/Counts.lean) prove the two columns, with `QuaternionComplexity.hamilton_min_products` in [Hamilton/Low.lean](lean/QuaternionComplexity/Hamilton/Low.lean) for the first row, and both show that any larger number of additions is attainable as well.

| Products | Least additions, every product live | Least additions, unused products allowed |
| --: | --: | --: |
| 0 to 7 | impossible | impossible |
| 8 | 25 | 25 |
| 9 | 23 | 23 |
| 10 | 21 | 21 |
| 11 | 19 | 19 |
| 12 | 16 | 16 |
| 13 | 17 | 16 |
| 14 | 16 | 16 |
| 15 | 15 | 15 |
| p at least 16 | p - 4 | 12 |

The front also settles the total cost and the cost under any prices. A total of 28 operations is attained only with 12 products and 16 additions or with 16 products and 12 additions (`QuaternionComplexity.hamilton_at_28` in [Hamilton/Front.lean](lean/QuaternionComplexity/Hamilton/Front.lean)), and `QuaternionComplexity.hamilton_28` in [High/Optimal.lean](lean/QuaternionComplexity/High/Optimal.lean) proves that 28 is the least total independently of the rows with few products. When a product costs a and an addition costs b, for positive integers a and b, `QuaternionComplexity.hamilton_price_iff` in [Hamilton/Prices.lean](lean/QuaternionComplexity/Hamilton/Prices.lean) identifies every cheapest pair: (16,12) when a < b, (12,16) when b < a < 9b/4, and (8,25) when a > 9b/4, with both neighboring pairs cheapest when a = b or a = 9b/4.

## Repository map

| Path | Contents |
| :-- | :-- |
| [lean/QuaternionComplexity/](lean/QuaternionComplexity) | The Lean library, imported as a whole by [QuaternionComplexity.lean](lean/QuaternionComplexity.lean) |
| [Model.lean](lean/QuaternionComplexity/Model.lean), [Maps.lean](lean/QuaternionComplexity/Maps.lean), [Coordinates.lean](lean/QuaternionComplexity/Coordinates.lean) | The circuit model, the operations, and their agreement with Mathlib's quaternions |
| [TensorRank.lean](lean/QuaternionComplexity/TensorRank.lean), [Hamilton/Ordered.lean](lean/QuaternionComplexity/Hamilton/Ordered.lean) | The tensor rank of multiplication over ordered fields |
| [TensorRank/](lean/QuaternionComplexity/TensorRank) | The other five bilinear ranks over arbitrary fields |
| [Split/](lean/QuaternionComplexity/Split) | The rank of multiplication over every field of characteristic other than two, and the rank of 2 × 2 matrix multiplication |
| [Inner/](lean/QuaternionComplexity/Inner) | The bounds on the rank of the quaternionic inner product |
| [Division/](lean/QuaternionComplexity/Division) | The circuit model with divisions, the inverse, and the sandwich product |
| [Hamilton/](lean/QuaternionComplexity/Hamilton), [Eight/](lean/QuaternionComplexity/Eight), [Eleven/](lean/QuaternionComplexity/Eleven), [High/](lean/QuaternionComplexity/High), [Residue/](lean/QuaternionComplexity/Residue), [Shape/](lean/QuaternionComplexity/Shape), [Slice/](lean/QuaternionComplexity/Slice), [Slab/](lean/QuaternionComplexity/Slab) | The multiplication front, the exact counts, and their finite certificates |
| [Imag/](lean/QuaternionComplexity/Imag), [Cross/](lean/QuaternionComplexity/Cross), [Square/](lean/QuaternionComplexity/Square), [Rot/](lean/QuaternionComplexity/Rot), [Hom/](lean/QuaternionComplexity/Hom) | The other operations |
| [Witness/](lean/QuaternionComplexity/Witness) | The 27 explicit circuits behind the upper bounds |
| [lean/Audit.lean](lean/Audit.lean) | The axiom audit of every declaration, with reports for the principal theorems |
| [data/programs/](data/programs) | The 27 circuits as straight-line programs, from which the modules in Witness/ are generated |
| [code/](code) | The Lean check, and the generators of the circuit and certificate modules |

## Checking the proofs

The proofs are checked with Lean 4.35.0, pinned in [lean-toolchain](lean-toolchain), against Mathlib v4.35.0 (commit `56a005855ea17e0b0958f73ec801ae140b0a1679`), as required by [lakefile.toml](lakefile.toml). From the repository root, fetch the compiled Mathlib, check the library, and run the tensor rank examples. The checker verifies that the library imports every module, runs the [axiom audit](lean/Audit.lean), and replays the whole library in Lean's kernel from an empty environment.

```sh
lake exe cache get
python3 code/check_lean.py --replay
lake env lean -DwarningAsError=true lean/TensorRankExamples.lean
```

With one Lean worker, the clean build takes about 40 minutes and the audit and the kernel replay about 30 minutes more, and each step reaches a peak memory use of about 4.5 GB.

Six Python programs, which need only the standard library, generate the circuit modules from [data/programs](data/programs) and the certificate modules from their own tables. They lie outside the proofs, since Lean checks every module they generate, and each of the following commands regenerates its modules in memory and fails if any differs from the committed file:

```sh
for g in generate imag_certificate residue_certificate shape_certificate slice_certificate rotation_certificate; do
  python3 code/$g.py --check
done
```

## Verification status

On 22 December 2026 the library, with all 307 of its modules, was built and checked. The audit found only `propext`, `Classical.choice`, and `Quot.sound` among the axioms of all 8,768 declarations and in all 530 named reports, Lean's kernel checker replayed the library and its imports from an empty environment, the six generators reproduced every generated module, and the 21 [examples](lean/TensorRankExamples.lean) compiled with warnings treated as errors.

The results were formalized in Lean, and this repository organized, by the AI models GPT-6.3 Astra and Claude Opus 5.5.

## License

The Lean library, the programs, and the scripts are released under the [MIT License](LICENSE).
