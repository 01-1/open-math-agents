import OMAStatements.S_mo_118417
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Tactic.FinCases

/-!
The witness is the stabilizer of the first of eight families of projective
spreads in the four-dimensional vector space. The certificate gives the action
of each elementary transvection on lines, spreads, and families.
-/

open scoped Matrix Pointwise

namespace ProofMo118417

private abbrev G := Matrix.SpecialLinearGroup (Fin 4) (ZMod 2)
private abbrev Point := Fin 16
private abbrev Line := Finset Point
private abbrev Spread := Finset Line
private abbrev Family := Finset Spread

private def coordinates (x : Point) (i : Fin 4) : ZMod 2 :=
  (x.val / 2 ^ i.val % 2 : ℕ)

private def point (v : Fin 4 → ZMod 2) : Point :=
  Fin.ofNat 16 ((v 0).val + 2 * (v 1).val + 4 * (v 2).val + 8 * (v 3).val)

private theorem point_coordinates : ∀ x, point (coordinates x) = x := by decide +kernel

private theorem coordinates_point : ∀ (v : Fin 4 → ZMod 2) (i : Fin 4),
    coordinates (point v) i = v i := by decide +kernel

private theorem coordinates_point_fun (v : Fin 4 → ZMod 2) :
    coordinates (point v) = v :=
  funext (coordinates_point v)

private instance : MulAction G Point where
  smul g x := point ((g : Matrix (Fin 4) (Fin 4) (ZMod 2)) *ᵥ coordinates x)
  one_smul x := by
    change point ((1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) *ᵥ coordinates x) = x
    rw [Matrix.one_mulVec, point_coordinates]
  mul_smul g h x := by
    change point ((↑(g * h) : Matrix (Fin 4) (Fin 4) (ZMod 2)) *ᵥ coordinates x) =
      point ((↑g : Matrix (Fin 4) (Fin 4) (ZMod 2)) *ᵥ
        coordinates (point ((↑h : Matrix (Fin 4) (Fin 4) (ZMod 2)) *ᵥ coordinates x)))
    rw [Matrix.SpecialLinearGroup.coe_mul, coordinates_point_fun, Matrix.mulVec_mulVec]

private def move (i j : Fin 4) (x : Point) : Point :=
  Fin.ofNat 16 (x.val ^^^ ((x.val / 2 ^ j.val % 2) * 2 ^ i.val))

private theorem move_eq : ∀ (i j : Fin 4) (x : Point), i ≠ j →
    point (Matrix.transvection i j (1 : ZMod 2) *ᵥ coordinates x) = move i j x := by
  decide +kernel

private theorem elementary_point {i j : Fin 4} (h : i ≠ j) (x : Point) :
    (Matrix.SpecialLinearGroup.transvection h 1 : G) • x = move i j x :=
  move_eq i j x h
/- The 35 projective lines and the 56 spreads, in lexicographic order.
   A spread partitions the fifteen nonzero vectors into five lines.
   Each of the eight families below contains 21 spreads. -/

private def linePoints : Vector Line 35 :=
  #v[{1, 2, 3},
    {1, 4, 5},
    {1, 6, 7},
    {1, 8, 9},
    {1, 10, 11},
    {1, 12, 13},
    {1, 14, 15},
    {2, 4, 6},
    {2, 5, 7},
    {2, 8, 10},
    {2, 9, 11},
    {2, 12, 14},
    {2, 13, 15},
    {3, 4, 7},
    {3, 5, 6},
    {3, 8, 11},
    {3, 9, 10},
    {3, 12, 15},
    {3, 13, 14},
    {4, 8, 12},
    {4, 9, 13},
    {4, 10, 14},
    {4, 11, 15},
    {5, 8, 13},
    {5, 9, 12},
    {5, 10, 15},
    {5, 11, 14},
    {6, 8, 14},
    {6, 9, 15},
    {6, 10, 12},
    {6, 11, 13},
    {7, 8, 15},
    {7, 9, 14},
    {7, 10, 13},
    {7, 11, 12}]

private def spreadLines : Vector (Finset (Fin 35)) 56 :=
  #v[{0, 19, 25, 30, 32},
    {0, 19, 26, 28, 33},
    {0, 20, 25, 27, 34},
    {0, 20, 26, 29, 31},
    {0, 21, 23, 28, 34},
    {0, 21, 24, 30, 31},
    {0, 22, 23, 29, 32},
    {0, 22, 24, 27, 33},
    {1, 9, 17, 30, 32},
    {1, 9, 18, 28, 34},
    {1, 10, 17, 27, 33},
    {1, 10, 18, 29, 31},
    {1, 11, 15, 28, 33},
    {1, 11, 16, 30, 31},
    {1, 12, 15, 29, 32},
    {1, 12, 16, 27, 34},
    {2, 9, 17, 20, 26},
    {2, 9, 18, 22, 24},
    {2, 10, 17, 21, 23},
    {2, 10, 18, 19, 25},
    {2, 11, 15, 20, 25},
    {2, 11, 16, 22, 23},
    {2, 12, 15, 21, 24},
    {2, 12, 16, 19, 26},
    {3, 7, 17, 26, 33},
    {3, 7, 18, 25, 34},
    {3, 8, 17, 21, 30},
    {3, 8, 18, 22, 29},
    {3, 11, 13, 25, 30},
    {3, 11, 14, 22, 33},
    {3, 12, 13, 26, 29},
    {3, 12, 14, 21, 34},
    {4, 7, 17, 23, 32},
    {4, 7, 18, 24, 31},
    {4, 8, 17, 20, 27},
    {4, 8, 18, 19, 28},
    {4, 11, 13, 23, 28},
    {4, 11, 14, 20, 31},
    {4, 12, 13, 24, 27},
    {4, 12, 14, 19, 32},
    {5, 7, 15, 25, 32},
    {5, 7, 16, 26, 31},
    {5, 8, 15, 21, 28},
    {5, 8, 16, 22, 27},
    {5, 9, 13, 26, 28},
    {5, 9, 14, 22, 32},
    {5, 10, 13, 25, 27},
    {5, 10, 14, 21, 31},
    {6, 7, 15, 24, 33},
    {6, 7, 16, 23, 34},
    {6, 8, 15, 20, 29},
    {6, 8, 16, 19, 30},
    {6, 9, 13, 24, 30},
    {6, 9, 14, 20, 34},
    {6, 10, 13, 23, 29},
    {6, 10, 14, 19, 33}]

private def familySpreads : Vector (Finset (Fin 56)) 8 :=
  #v[{0, 3, 4, 10, 13, 14, 17, 20, 23, 25, 26, 29, 32, 35, 38, 43, 44, 47, 48, 53, 54},
    {0, 3, 7, 9, 13, 14, 18, 20, 23, 24, 27, 31, 33, 34, 36, 42, 45, 46, 49, 52, 55},
    {0, 4, 7, 11, 12, 15, 16, 21, 22, 25, 26, 30, 32, 35, 37, 41, 45, 46, 50, 52, 55},
    {1, 2, 5, 9, 10, 14, 16, 19, 21, 27, 28, 31, 32, 37, 38, 41, 42, 45, 48, 51, 54},
    {1, 2, 6, 9, 10, 13, 16, 19, 22, 26, 29, 30, 33, 36, 39, 40, 43, 47, 49, 50, 52},
    {1, 5, 6, 8, 11, 15, 17, 18, 20, 25, 29, 30, 34, 36, 39, 41, 42, 46, 48, 51, 53},
    {2, 5, 6, 8, 11, 12, 17, 18, 23, 24, 28, 31, 35, 37, 38, 40, 43, 44, 49, 50, 55},
    {3, 4, 7, 8, 12, 15, 19, 21, 22, 24, 27, 28, 33, 34, 39, 40, 44, 47, 51, 53, 54}]

/- Rows are indexed by 4i + j for the elementary transvection
   adding coordinate j to coordinate i. The diagonal rows are identities.
   Each row packs its outputs into bytes, with output 0 at the low end. -/

private def linePermutation : Vector ℕ 16 :=
  #v[0x2221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
    0x1d1e1c1b2122201f191a1817151614130c0b0a0908071211100f0e0d06050403020100,
    0x1e1d1c1b2221201f161514131a1918171112100f0d0e0b0c0a09070806050403020100,
    0x21221f201d1e1b1c191a17181516131411120f100e0d0b0c090a080706050403020100,
    0x18191a171c1d1e1b2021221f141516130605040302010c0b0a0908071211100f0e0d00,
    0x2221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
    0x1a191817161514132221201f1e1d1c1b1112100f0d0e0c0b0a09080705060403010200,
    0x201f22211c1b1e1d18171a191413161511120f100e0d0c0b0a09080705060304020100,
    0x1110120f1c1d1e1b06040503161514132022211f020d0a0b0c0900071a1819170e0108,
    0x1112100f0c0b0a09191a1817161514132122201f080d1e1d1c1b0e0704050603000102,
    0x2221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
    0x1f2021221c1b1e1d191a171816151413100f12110e0d0a090c0b080704030605020100,
    0x1119061f0e1d021b122105170d1501131a22040f1e16080b00090c07201810031c140a,
    0x110c1c1f120b201b0e0818170d0714131e220a0f1a16211d1009191502050003060104,
    0x16191c1f1a15201b1e211417221d18130e0d100f121108070a090c0b02010403060500,
    0x2221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100]

private def spreadPermutation : Vector ℕ 16 :=
  #v[0x37363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
    0x33313230373536342b292a282f2d2e2c23212220272526241b191a181f1d1e1c13111210171516140b090a080f0d0e0c0504070602030001,
    0x36373435313033322e2f2c2d29282b2a24252627202122231c1d1e1f18191a1b15141716121310110d0c0f0e0a0b08090301020007050604,
    0x35343736323330312d2c2f2e2a2b282925242726222320211d1c1f1e1a1b181914151617101112130c0d0e0f08090a0b0405060700010203,
    0x130b1109231b2119120a1008221a2018170f150d332b3129160e140c322a3028271f251d372f352d261e241c362e342c0203040506070001,
    0x37363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
    0x2e2f2c2d2b2a2928363734353332313026272425222320211e1f1c1d1a1b18190f0e0d0c0a0b080917161514121310110005060304010207,
    0x2f2e2d2c2a2b282937363534323330311f1e1d1c1a1b1819272625242223202116171415121310110e0f0c0d0a0b08090302010007060504,
    0x171e102c010318291626113407053021132e141c000228191236152406042031372f1d25271f2d350a0b0c0d0e0f08092b1b2a1a32223323,
    0x23242226272520212a2c2b2e2d2f282933343236373530311a1c1b1e1d1f18190005060301040702080d0e0b0c090a0f1115161214101317,
    0x37363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100,
    0x27262524232221201f1e1d1c1b1a191837363534333231302f2e2d2c2b2a292813121110171615140b0a09080f0e0d0c0607040502030001,
    0x0006082d270e20280507341126162130332b0d15170f29311a1b1c1d1e1f1819232a240c01042c0922322514030210352e362f120b0a1337,
    0x1715101113141216292b2c2d2e282f2a0107030600020504181d1e1b1c191a1f37303632333134350a0c0b0e0d0f08092624212025222723,
    0x13121110171615140b0a09080f0e0d0c23222120272625241b1a19181f1e1d1c33323130373635342b2a29282f2e2d2c0204030605070001,
    0x37363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100]

private def familyPermutation : Vector ℕ 16 :=
  #v[0x0706050403020100,
    0x0607020001050304,
    0x0103040506000702,
    0x0205060304070001,
    0x0607000102030405,
    0x0706050403020100,
    0x0005060304010207,
    0x0104030605000702,
    0x0401030705000602,
    0x0502070304060001,
    0x0706050403020100,
    0x0607020100050403,
    0x0500070304010206,
    0x0301040507000602,
    0x0607000201040305,
    0x0706050403020100]

private def transvectionIndex (i j : Fin 4) : Fin 16 :=
  ⟨4 * i.val + j.val, by omega⟩

private def line (l : Fin 35) : Line := linePoints.get l

private def spread (s : Fin 56) : Spread := (spreadLines.get s).image line

private def family (k : Fin 8) : Family := (familySpreads.get k).image spread

private def permutationEntry {n : ℕ} [NeZero n] (table : Vector ℕ 16)
    (i j : Fin 4) (k : Fin n) : Fin n :=
  Fin.ofNat n ((table.get (transvectionIndex i j) >>> (8 * k.val)) % 256)

private def moveLine := permutationEntry (n := 35) linePermutation

private def moveSpread := permutationEntry (n := 56) spreadPermutation

private def moveFamily := permutationEntry (n := 8) familyPermutation

set_option maxHeartbeats 0 in
private theorem line_table (i j : Fin 4) (h : i ≠ j) : ∀ l,
    (line l).image (move i j) = line (moveLine i j l) := by
  fin_cases i <;> fin_cases j <;> first | contradiction | decide +kernel

set_option maxHeartbeats 0 in
private theorem spread_table (i j : Fin 4) (h : i ≠ j) : ∀ s,
    (spreadLines.get s).image (moveLine i j) = spreadLines.get (moveSpread i j s) := by
  fin_cases i <;> fin_cases j <;> first | contradiction | decide +kernel

set_option maxHeartbeats 0 in
private theorem family_table (i j : Fin 4) (h : i ≠ j) : ∀ k,
    (familySpreads.get k).image (moveSpread i j) = familySpreads.get (moveFamily i j k) := by
  fin_cases i <;> fin_cases j <;> first | contradiction | decide +kernel

private abbrev elementary {i j : Fin 4} (h : i ≠ j) : G :=
  Matrix.SpecialLinearGroup.transvection h 1

private theorem elementary_line {i j : Fin 4} (h : i ≠ j) (l : Fin 35) :
    elementary h • line l = line (moveLine i j l) := by
  rw [Finset.smul_finset_def]
  simpa only [elementary_point h] using line_table i j h l

private theorem elementary_spread {i j : Fin 4} (h : i ≠ j) (s : Fin 56) :
    elementary h • spread s = spread (moveSpread i j s) := by
  unfold spread
  rw [Finset.smul_finset_def, Finset.image_image, ← spread_table i j h, Finset.image_image]
  simp only [Function.comp_def, elementary_line h]

private theorem elementary_family {i j : Fin 4} (h : i ≠ j) (k : Fin 8) :
    elementary h • family k = family (moveFamily i j k) := by
  unfold family
  rw [Finset.smul_finset_def, Finset.image_image, ← family_table i j h, Finset.image_image]
  simp only [Function.comp_def, elementary_spread h]

private theorem coefficient : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide

private theorem elementary_induction (P : G → Prop) (g : G)
    (hOne : P 1)
    (hElementary : ∀ (i j : Fin 4) (h : i ≠ j), P (elementary h))
    (hMul : ∀ a b : G, P a → P b → P (a * b)) : P g := by
  have hTrans (i j : Fin 4) (h : i ≠ j) (c : ZMod 2) :
      P (Matrix.SpecialLinearGroup.transvection h c) := by
    rcases coefficient c with rfl | rfl
    · simpa only [Matrix.SpecialLinearGroup.transvection_coeff_zero] using hOne
    · exact hElementary i j h
  have hDiag (i j : Fin 4) (h : i ≠ j) {c : ZMod 2} (hc : c ≠ 0) :
      P (Matrix.SpecialLinearGroup.diag2n h c hc) := by
    obtain rfl := (coefficient c).resolve_left hc
    have hIdentity : (Matrix.SpecialLinearGroup.diag2n h 1 hc : G) = 1 := by
      apply Subtype.ext
      change (Matrix.SpecialLinearGroup.diag2n h 1 hc).val = (1 : Matrix (Fin 4) (Fin 4) (ZMod 2))
      simp only [Matrix.SpecialLinearGroup.diag2n_coe, inv_one, ite_self, Matrix.diagonal_one]
    simpa only [hIdentity] using hOne
  exact Matrix.SpecialLinearGroup.diagonal_transvection_induction'
    (ι := Fin 4) (F := ZMod 2) P g hDiag hTrans hMul

private def MapsFamilies (g : G) : Prop :=
  ∀ k : Fin 8, ∃ j : Fin 8, g • family k = family j

/-- Elementary transvections preserve the eight families, hence so does the whole group. -/
private theorem preserves_families (g : G) : MapsFamilies g := by
  refine elementary_induction MapsFamilies g ?_ ?_ ?_
  · intro k
    exact ⟨k, one_smul G _⟩
  · intro i j hij k
    exact ⟨moveFamily i j k, elementary_family hij k⟩
  · intro a b ha hb k
    obtain ⟨l, hl⟩ := hb k
    obtain ⟨j, hj⟩ := ha l
    exact ⟨j, by rw [mul_smul, hl, hj]⟩

private theorem all_in_orbit (k : Fin 8) : family k ∈ MulAction.orbit G (family 0) := by
  fin_cases k
  · exact MulAction.mem_orbit_self _
  · exact ⟨elementary (i := 0) (j := 3) (by decide), elementary_family (by decide) 0⟩
  · exact ⟨elementary (i := 0) (j := 2) (by decide), elementary_family (by decide) 0⟩
  · exact ⟨elementary (i := 2) (j := 3) (by decide), elementary_family (by decide) 0⟩
  · exact ⟨elementary (i := 0) (j := 1) (by decide), elementary_family (by decide) 0⟩
  · exact ⟨elementary (i := 1) (j := 0) (by decide), elementary_family (by decide) 0⟩
  · exact ⟨elementary (i := 3) (j := 0) (by decide), elementary_family (by decide) 0⟩
  · exact ⟨elementary (i := 1) (j := 2) (by decide), elementary_family (by decide) 0⟩

private def eightFamilies : Finset Family := Finset.univ.image family

private theorem orbit_eq_families : MulAction.orbit G (family 0) = (eightFamilies : Set Family) := by
  ext s
  change (∃ g : G, g • family 0 = s) ↔ s ∈ eightFamilies
  simp only [eightFamilies, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨g, rfl⟩
    obtain ⟨k, hk⟩ := preserves_families g 0
    exact ⟨k, hk.symm⟩
  · rintro ⟨k, rfl⟩
    exact all_in_orbit k

set_option maxHeartbeats 0 in
private theorem eightFamilies_card : eightFamilies.card = 8 := by decide +kernel

end ProofMo118417

open ProofMo118417 in
theorem OMA.solution : type_of% @OMA.S_mo_118417.main := by
  refine ⟨MulAction.stabilizer G (family 0), ?_⟩
  rw [MulAction.index_stabilizer, orbit_eq_families, Set.ncard_coe_finset, eightFamilies_card]
