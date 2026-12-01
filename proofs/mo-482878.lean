import OMAStatements.S_mo_482878

namespace OMA.Mo482878

lemma prod_range_eq_list {α : Type*} [CommMonoid α] (f : ℕ → α) :
    ∀ n : ℕ, ∏ i ∈ Finset.range n, f i = ((List.range n).map f).prod
  | 0 => by simp
  | n + 1 => by
    rw [Finset.prod_range_succ, prod_range_eq_list f n, List.range_succ, List.map_append,
      List.map_singleton, List.prod_append, List.prod_singleton]

lemma prod_Ico_eq_list {α : Type*} [CommMonoid α] (a b : ℕ) (f : ℕ → α) :
    ∏ x ∈ Finset.Ico a b, f x = ((List.range (b - a)).map fun t => f (a + t)).prod := by
  rw [Finset.prod_Ico_eq_prod_range, prod_range_eq_list]

lemma Ioo_nat_eq_Ico (a b : ℕ) : Finset.Ioo a b = Finset.Ico (a + 1) b := by
  ext x
  simp only [Finset.mem_Ioo, Finset.mem_Ico]
  omega

def glNum (k : ℕ) (μ : List ℕ) : ℤ :=
  ((List.range μ.length).map fun (i : ℕ) =>
    ((List.range (μ.getD i 0)).map fun (j : ℕ) => (k : ℤ) + j - i).prod).prod

def glDen (μ : List ℕ) : ℤ :=
  ((List.range μ.length).map fun (i : ℕ) =>
    ((List.range (μ.getD i 0)).map fun (j : ℕ) =>
      (μ.getD i 0 : ℤ) - j + OMA.S_mo_482878.col μ j - i - 1).prod).prod

def spNum (n : ℕ) (lam : List ℕ) : ℤ :=
  ((List.range n).map fun (i : ℕ) =>
    ((List.range (n - (i + 1))).map fun (t : ℕ) =>
      let j := i + 1 + t
      let li := (lam.getD i 0 : ℤ) + n - i
      let lj := (lam.getD j 0 : ℤ) + n - j
      (li - lj) * (li + lj)).prod).prod *
    ((List.range n).map fun (i : ℕ) => (lam.getD i 0 : ℤ) + n - i).prod

def spDen (n : ℕ) : ℤ :=
  ((List.range n).map fun (i : ℕ) =>
    ((List.range (n - (i + 1))).map fun (t : ℕ) =>
      let j := i + 1 + t
      let mi := (n : ℤ) - i
      let mj := (n : ℤ) - j
      (mi - mj) * (mi + mj)).prod).prod *
    ((List.range n).map fun (i : ℕ) => (n : ℤ) - i).prod

def rhsNum (n k : ℕ) : ℤ :=
  (2 : ℤ) ^ (n * (k - 1)) *
    ((List.range n).map fun (ti : ℕ) =>
      let i := 1 + ti
      ((List.range (n + 1 - i)).map fun (tj : ℕ) =>
        let j := i + tj
        (k : ℤ) + i + j).prod).prod

def rhsDen (n : ℕ) : ℤ :=
  ((List.range n).map fun (ti : ℕ) =>
    let i := 1 + ti
    ((List.range (n + 1 - i)).map fun (tj : ℕ) =>
      let j := i + tj
      (i : ℤ) + j - 1).prod).prod

lemma list_prod_intCast (l : List ℤ) : ((l.prod : ℤ) : ℚ) = (l.map (Int.cast : ℤ → ℚ)).prod := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

lemma list_map_prod_intCast {α : Type*} (l : List α) (f : α → ℤ) :
    (((l.map f).prod : ℤ) : ℚ) = (l.map fun x => (f x : ℚ)).prod := by
  rw [list_prod_intCast, List.map_map]
  rfl

lemma glDim_eq_div (k : ℕ) (μ : List ℕ) :
    OMA.S_mo_482878.glDim k μ = (glNum k μ : ℚ) / (glDen μ : ℚ) := by
  simp only [OMA.S_mo_482878.glDim, Finset.prod_div_distrib, glNum, glDen, prod_range_eq_list]
  congr 1
  · rw [list_map_prod_intCast (l := List.range μ.length)]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    rw [list_map_prod_intCast (l := List.range (μ.getD i 0))]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    push_cast; rfl
  · rw [list_map_prod_intCast (l := List.range μ.length)]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    rw [list_map_prod_intCast (l := List.range (μ.getD i 0))]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    push_cast; rfl

lemma spDim_eq_div (n : ℕ) (lam : List ℕ) :
    OMA.S_mo_482878.spDim n lam = (spNum n lam : ℚ) / (spDen n : ℚ) := by
  simp only [OMA.S_mo_482878.spDim, Ioo_nat_eq_Ico, Finset.prod_div_distrib, div_mul_div_comm,
    spNum, spDen, prod_Ico_eq_list, prod_range_eq_list, Int.cast_mul]
  congr 1
  · congr 1
    · rw [list_map_prod_intCast (l := List.range n)]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      rw [list_map_prod_intCast (l := List.range (n - (i + 1)))]
      congr 1
      refine List.map_congr_left fun t _ => ?_
      push_cast; rfl
    · rw [list_map_prod_intCast (l := List.range n)]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      push_cast; rfl
  · congr 1
    · rw [list_map_prod_intCast (l := List.range n)]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      rw [list_map_prod_intCast (l := List.range (n - (i + 1)))]
      congr 1
      refine List.map_congr_left fun t _ => ?_
      push_cast; rfl
    · rw [list_map_prod_intCast (l := List.range n)]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      push_cast; rfl

lemma rhs_eq_div (n k : ℕ) :
    (2 : ℚ) ^ (n * (k - 1)) * ∏ i ∈ Finset.Icc 1 n, ∏ j ∈ Finset.Icc i n,
      ((k : ℚ) + i + j) / ((i : ℚ) + j - 1) = (rhsNum n k : ℚ) / (rhsDen n : ℚ) := by
  simp only [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one, Finset.prod_div_distrib,
    mul_div_assoc', rhsNum, rhsDen, prod_Ico_eq_list, Nat.add_sub_cancel, Int.cast_mul,
    Int.cast_pow, Int.cast_ofNat]
  congr 1
  · congr 2
    rw [list_map_prod_intCast (l := List.range n)]
    congr 1
    refine List.map_congr_left fun ti _ => ?_
    rw [list_map_prod_intCast (l := List.range (n + 1 - (1 + ti)))]
    congr 1
    refine List.map_congr_left fun tj _ => ?_
    push_cast; rfl
  · rw [list_map_prod_intCast (l := List.range n)]
    congr 1
    refine List.map_congr_left fun ti _ => ?_
    rw [list_map_prod_intCast (l := List.range (n + 1 - (1 + ti)))]
    congr 1
    refine List.map_congr_left fun tj _ => ?_
    push_cast; rfl

def checkCase (n k : ℕ) (vals : List (ℤ × ℤ)) (r : ℤ) : Bool :=
  spDen n != 0 &&
  rhsDen n != 0 &&
  rhsNum n k == r * rhsDen n &&
  (OMA.S_mo_482878.boxPartitions n k).length == vals.length &&
  (((OMA.S_mo_482878.boxPartitions n k).zip vals).all fun p =>
    glDen (OMA.S_mo_482878.conjugate k p.1) != 0 &&
    glNum k (OMA.S_mo_482878.conjugate k p.1) == p.2.1 * glDen (OMA.S_mo_482878.conjugate k p.1) &&
    spNum n p.1 == p.2.2 * spDen n) &&
  (vals.map fun p => p.1 * p.2).sum == r

lemma sum_map_eq_of_zip (k n : ℕ) (hsp : spDen n ≠ 0) :
    ∀ (parts : List (List ℕ)) (vals : List (ℤ × ℤ)),
      parts.length = vals.length →
      (∀ p ∈ parts.zip vals,
        glDen (OMA.S_mo_482878.conjugate k p.1) ≠ 0 ∧
        glNum k (OMA.S_mo_482878.conjugate k p.1) = p.2.1 * glDen (OMA.S_mo_482878.conjugate k p.1) ∧
        spNum n p.1 = p.2.2 * spDen n) →
      (parts.map fun lam =>
        OMA.S_mo_482878.glDim k (OMA.S_mo_482878.conjugate k lam) *
          OMA.S_mo_482878.spDim n lam).sum =
        (((vals.map fun p => p.1 * p.2).sum : ℤ) : ℚ)
  | [], [], _, _ => by simp
  | lam :: lams, (g, s) :: rest, hlen, hall => by
    simp only [List.length_cons, Nat.succ_inj] at hlen
    have h0 := hall (lam, (g, s)) (by simp [List.zip_cons_cons])
    have hrest : ∀ p ∈ lams.zip rest,
        glDen (OMA.S_mo_482878.conjugate k p.1) ≠ 0 ∧
        glNum k (OMA.S_mo_482878.conjugate k p.1) = p.2.1 * glDen (OMA.S_mo_482878.conjugate k p.1) ∧
        spNum n p.1 = p.2.2 * spDen n :=
      fun p hp => hall p (by simp [List.zip_cons_cons, hp])
    have ih := sum_map_eq_of_zip k n hsp lams rest hlen hrest
    rcases h0 with ⟨hgD, hgN, hsN⟩
    have hgQ : OMA.S_mo_482878.glDim k (OMA.S_mo_482878.conjugate k lam) = (g : ℚ) := by
      rw [glDim_eq_div, div_eq_iff (Int.cast_ne_zero.mpr hgD)]
      exact_mod_cast hgN
    have hsQ : OMA.S_mo_482878.spDim n lam = (s : ℚ) := by
      rw [spDim_eq_div, div_eq_iff (Int.cast_ne_zero.mpr hsp)]
      exact_mod_cast hsN
    simp only [List.map_cons, List.sum_cons, hgQ, hsQ, ih, Int.cast_add, Int.cast_mul]

lemma checkCase_sound (n k : ℕ) (vals : List (ℤ × ℤ)) (r : ℤ)
    (h : checkCase n k vals r = true) :
    ((OMA.S_mo_482878.boxPartitions n k).map fun lam =>
      OMA.S_mo_482878.glDim k (OMA.S_mo_482878.conjugate k lam) *
        OMA.S_mo_482878.spDim n lam).sum =
      (2 : ℚ) ^ (n * (k - 1)) * ∏ i ∈ Finset.Icc 1 n, ∏ j ∈ Finset.Icc i n,
        ((k : ℚ) + i + j) / ((i : ℚ) + j - 1) := by
  simp only [checkCase, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨hsp, hrD⟩, hrN⟩, hlen⟩, hall⟩, hsum⟩
  have hsum_eq := sum_map_eq_of_zip k n hsp _ vals hlen (fun p hp => by
    have hp' := hall p hp
    exact ⟨hp'.1.1, hp'.1.2, hp'.2⟩)
  rw [hsum_eq, hsum, rhs_eq_div, eq_comm, div_eq_iff (Int.cast_ne_zero.mpr hrD)]
  exact_mod_cast hrN
def vals_1_1 : List (ℤ × ℤ) := [(1, 1), (1, 2)]
lemma case_1_1 : checkCase 1 1 vals_1_1 3 = true := by decide
def vals_1_2 : List (ℤ × ℤ) := [(1, 1), (2, 2), (1, 3)]
lemma case_1_2 : checkCase 1 2 vals_1_2 8 = true := by decide
def vals_1_3 : List (ℤ × ℤ) := [(1, 1), (3, 2), (3, 3), (1, 4)]
lemma case_1_3 : checkCase 1 3 vals_1_3 20 = true := by decide
def vals_1_4 : List (ℤ × ℤ) := [(1, 1), (4, 2), (6, 3), (4, 4), (1, 5)]
lemma case_1_4 : checkCase 1 4 vals_1_4 48 = true := by decide
def vals_2_1 : List (ℤ × ℤ) := [(1, 1), (1, 4), (1, 5)]
lemma case_2_1 : checkCase 2 1 vals_2_1 10 = true := by decide
def vals_2_2 : List (ℤ × ℤ) := [(1, 1), (2, 4), (3, 5), (1, 10), (2, 16), (1, 14)]
lemma case_2_2 : checkCase 2 2 vals_2_2 80 = true := by decide
def vals_2_3 : List (ℤ × ℤ) := [(1, 1), (3, 4), (6, 5), (3, 10), (8, 16), (6, 14), (1, 20), (3, 35), (3, 40), (1, 30)]
lemma case_2_3 : checkCase 2 3 vals_2_3 560 = true := by decide
def vals_2_4 : List (ℤ × ℤ) := [(1, 1), (4, 4), (10, 5), (6, 10), (20, 16), (20, 14), (4, 20), (15, 35), (20, 40), (10, 30), (1, 35), (4, 64), (6, 81), (4, 80), (1, 55)]
lemma case_2_4 : checkCase 2 4 vals_2_4 3584 = true := by decide
def vals_3_1 : List (ℤ × ℤ) := [(1, 1), (1, 6), (1, 14), (1, 14)]
lemma case_3_1 : checkCase 3 1 vals_3_1 35 = true := by decide
def vals_3_2 : List (ℤ × ℤ) := [(1, 1), (2, 6), (3, 14), (4, 14), (1, 21), (2, 64), (3, 70), (1, 90), (2, 126), (1, 84)]
lemma case_3_2 : checkCase 3 2 vals_3_2 896 = true := by decide
def vals_3_3 : List (ℤ × ℤ) := [(1, 1), (3, 6), (6, 14), (10, 14), (3, 21), (8, 64), (15, 70), (6, 90), (15, 126), (10, 84), (1, 56), (3, 189), (6, 216), (3, 350), (8, 512), (6, 378), (1, 385), (3, 616), (3, 594), (1, 330)]
lemma case_3_3 : checkCase 3 3 vals_3_3 18816 = true := by decide
def vals_3_4 : List (ℤ × ℤ) := [(1, 1), (4, 6), (10, 14), (20, 14), (6, 21), (20, 64), (45, 70), (20, 90), (60, 126), (50, 84), (4, 56), (15, 189), (36, 216), (20, 350), (64, 512), (60, 378), (10, 385), (36, 616), (45, 594), (20, 330), (1, 126), (4, 448), (10, 525), (6, 924), (20, 1386), (20, 1078), (4, 1344), (15, 2205), (20, 2240), (10, 1386), (1, 1274), (4, 2184), (6, 2457), (4, 2002), (1, 1001)]
lemma case_3_4 : checkCase 3 4 vals_3_4 344064 = true := by decide
def vals_4_1 : List (ℤ × ℤ) := [(1, 1), (1, 8), (1, 27), (1, 48), (1, 42)]
lemma case_4_1 : checkCase 4 1 vals_4_1 126 = true := by decide
def vals_4_2 : List (ℤ × ℤ) := [(1, 1), (2, 8), (3, 27), (4, 48), (5, 42), (1, 36), (2, 160), (3, 315), (4, 288), (1, 308), (2, 792), (3, 792), (1, 825), (2, 1056), (1, 594)]
lemma case_4_2 : checkCase 4 2 vals_4_2 10752 = true := by decide
def vals_4_3 : List (ℤ × ℤ) := [(1, 1), (3, 8), (6, 27), (10, 48), (15, 42), (3, 36), (8, 160), (15, 315), (24, 288), (6, 308), (15, 792), (27, 792), (10, 825), (24, 1056), (15, 594), (1, 120), (3, 594), (6, 1232), (10, 1155), (3, 1512), (8, 4096), (15, 4200), (6, 4752), (15, 6237), (10, 3696), (1, 2184), (3, 6552), (6, 7020), (3, 10010), (8, 13728), (6, 9009), (1, 8008), (3, 12012), (3, 10296), (1, 4719)]
lemma case_4_3 : checkCase 4 3 vals_4_3 709632 = true := by decide
def vals_4_4 : List (ℤ × ℤ) := [(1, 1), (4, 8), (10, 27), (20, 48), (35, 42), (6, 36), (20, 160), (45, 315), (84, 288), (20, 308), (60, 792), (126, 792), (50, 825), (140, 1056), (105, 594), (4, 120), (15, 594), (36, 1232), (70, 1155), (20, 1512), (64, 4096), (140, 4200), (60, 4752), (175, 6237), (140, 3696), (10, 2184), (36, 6552), (84, 7020), (45, 10010), (140, 13728), (126, 9009), (20, 8008), (70, 12012), (84, 10296), (35, 4719), (1, 330), (4, 1728), (10, 3696), (20, 3520), (6, 4914), (20, 13728), (45, 14300), (20, 16848), (60, 22464), (50, 13728), (4, 9408), (15, 29106), (36, 31680), (20, 47040), (64, 65536), (60, 44352), (10, 42042), (36, 64064), (45, 56628), (20, 27456), (1, 11340), (4, 36960), (10, 41250), (6, 66528), (20, 95040), (20, 67760), (4, 78624), (15, 122850), (20, 114400), (10, 61776), (1, 53508), (4, 87360), (6, 90090), (4, 64064), (1, 26026)]
lemma case_4_4 : checkCase 4 4 vals_4_4 38928384 = true := by decide
end OMA.Mo482878

theorem OMA.solution : type_of% @OMA.S_mo_482878.main := by
  intro n hn k hk
  simp only [Finset.mem_Icc] at hn hk
  rcases hn with ⟨hn1, hn4⟩
  rcases hk with ⟨hk1, hk4⟩
  interval_cases n <;> interval_cases k
  · exact OMA.Mo482878.checkCase_sound 1 1 _ _ OMA.Mo482878.case_1_1
  · exact OMA.Mo482878.checkCase_sound 1 2 _ _ OMA.Mo482878.case_1_2
  · exact OMA.Mo482878.checkCase_sound 1 3 _ _ OMA.Mo482878.case_1_3
  · exact OMA.Mo482878.checkCase_sound 1 4 _ _ OMA.Mo482878.case_1_4
  · exact OMA.Mo482878.checkCase_sound 2 1 _ _ OMA.Mo482878.case_2_1
  · exact OMA.Mo482878.checkCase_sound 2 2 _ _ OMA.Mo482878.case_2_2
  · exact OMA.Mo482878.checkCase_sound 2 3 _ _ OMA.Mo482878.case_2_3
  · exact OMA.Mo482878.checkCase_sound 2 4 _ _ OMA.Mo482878.case_2_4
  · exact OMA.Mo482878.checkCase_sound 3 1 _ _ OMA.Mo482878.case_3_1
  · exact OMA.Mo482878.checkCase_sound 3 2 _ _ OMA.Mo482878.case_3_2
  · exact OMA.Mo482878.checkCase_sound 3 3 _ _ OMA.Mo482878.case_3_3
  · exact OMA.Mo482878.checkCase_sound 3 4 _ _ OMA.Mo482878.case_3_4
  · exact OMA.Mo482878.checkCase_sound 4 1 _ _ OMA.Mo482878.case_4_1
  · exact OMA.Mo482878.checkCase_sound 4 2 _ _ OMA.Mo482878.case_4_2
  · exact OMA.Mo482878.checkCase_sound 4 3 _ _ OMA.Mo482878.case_4_3
  · exact OMA.Mo482878.checkCase_sound 4 4 _ _ OMA.Mo482878.case_4_4
