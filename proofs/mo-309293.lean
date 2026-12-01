import OMAStatements.S_mo_309293
import Mathlib

open OMA.S_mo_309293

open scoped BigOperators

namespace Mo309293

/-!
Dyadic edge sampling and longest-path ranks give a variant of fedja's
counterexample, written up by Zachary Chase at https://math.stackexchange.com/questions/2897003.
-/

private abbrev Cube : ℕ → Type
  | 0 => Unit
  | m + 1 => Cube m ⊕ Cube m

private instance cubeFintype (m : ℕ) : Fintype (Cube m) := by
  induction m with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ m ih =>
    letI := ih
    exact inferInstanceAs (Fintype (Cube m ⊕ Cube m))

private def cubeEquiv (m : ℕ) : Cube m ≃ Fin (2 ^ m) := by
  induction m with
  | zero =>
    change Unit ≃ Fin 1
    exact Equiv.ofUnique _ _
  | succ m ih =>
    exact ((Equiv.sumCongr ih ih).trans finSumFinEquiv).trans
      (finCongr (by rw [pow_succ, Nat.mul_two]))

private lemma cube_card (m : ℕ) : Fintype.card (Cube m) = 2 ^ m := by
  simpa using Fintype.card_congr (cubeEquiv m)

private lemma cube_sum {R : Type*} [AddCommMonoid R] (m : ℕ) (f : Cube (m+1) → R) :
    ∑ x, f x = (∑ x : Cube m, f (Sum.inl x)) + ∑ x : Cube m, f (Sum.inr x) := by
  exact Fintype.sum_sum_type (α₁ := Cube m) (α₂ := Cube m) f

private def size (m : ℕ) : ℝ := 2 ^ m

private lemma size_pos (m : ℕ) : 0 < size m := by unfold size; positivity

private lemma size_succ (m : ℕ) : size (m+1) = 2 * size m := by
  simp [size, pow_succ, mul_comm]

private lemma card_real (m : ℕ) : (Fintype.card (Cube m) : ℝ) = size m := by
  rw [cube_card]
  norm_num [size]

/-- At each scale the weight from the first half to the second half
is the reciprocal of the size of one half. -/
private noncomputable def weight : (m : ℕ) → Cube m → Cube m → ℝ
  | 0, _, _ => 0
  | m+1, .inl x, .inl y => weight m x y
  | m+1, .inl _, .inr _ => (size m)⁻¹
  | _m+1, .inr _, .inl _ => 0
  | m+1, .inr x, .inr y => weight m x y

private lemma weight_nonneg (m : ℕ) (x y : Cube m) : 0 ≤ weight m x y := by
  induction m with
  | zero => simp [weight]
  | succ m ih =>
    change Cube m ⊕ Cube m at x y
    cases x <;> cases y <;> simp [weight, ih, (size_pos m).le]

private lemma weight_support (m : ℕ) (x y : Cube m) (h : weight m x y ≠ 0) :
    cubeEquiv m x < cubeEquiv m y := by
  induction m with
  | zero => simp [weight] at h
  | succ m ih =>
    change Cube m ⊕ Cube m at x y
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        have hxy := ih x y h
        simpa [cubeEquiv, Fin.lt_def, -Fin.val_fin_lt] using hxy
      | inr y =>
        have hx := (cubeEquiv m x).isLt
        simp [cubeEquiv, Fin.lt_def, -Fin.val_fin_lt]
        omega
    | inr x =>
      cases y with
      | inl y => simp [weight] at h
      | inr y =>
        have hxy := ih x y h
        simpa [cubeEquiv, Fin.lt_def, -Fin.val_fin_lt] using hxy

private lemma sum_cross_weight (m : ℕ) : (∑ _ : Cube m, (size m)⁻¹) = 1 := by
  simp [card_real, (size_pos m).ne']

private lemma weight_row (m : ℕ) (x : Cube m) : (∑ y, weight m x y) ≤ m := by
  induction m with
  | zero => simp [weight]
  | succ m ih =>
    rw [cube_sum]
    change Cube m ⊕ Cube m at x
    cases x with
    | inl x =>
      simp only [weight, sum_cross_weight, Nat.cast_succ]
      linarith [ih x]
    | inr x =>
      simp [weight]
      linarith [ih x]

private lemma weight_col (m : ℕ) (y : Cube m) : (∑ x, weight m x y) ≤ m := by
  induction m with
  | zero => simp [weight]
  | succ m ih =>
    rw [cube_sum]
    change Cube m ⊕ Cube m at y
    cases y with
    | inl y =>
      simp [weight]
      linarith [ih y]
    | inr y =>
      simp only [weight, sum_cross_weight, Nat.cast_succ]
      linarith [ih y]

private noncomputable def distribution {m L : ℕ} (f : Cube m → Fin L) (i : Fin L) : ℝ :=
  (∑ x, if f x ≤ i then 1 else 0) / size m

private noncomputable def energy {m L : ℕ} (f : Cube m → Fin L) : ℝ :=
  ∑ i, (distribution f i)^2

private noncomputable def cross {m L : ℕ} (f g : Cube m → Fin L) : ℝ :=
  (∑ x, distribution g (f x)) / size m

private noncomputable def cost {m L : ℕ} (f : Cube m → Fin L) : ℝ :=
  (∑ x, ∑ y, if f y ≤ f x then weight m x y else 0) / size m

private lemma energy_nonneg {m L : ℕ} (f : Cube m → Fin L) : 0 ≤ energy f := by
  unfold energy
  positivity

private lemma energy_le {m L : ℕ} (f : Cube m → Fin L) : energy f ≤ L := by
  unfold energy
  calc
    _ ≤ ∑ _ : Fin L, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      have h₀ : 0 ≤ distribution f i :=
        div_nonneg (Finset.sum_nonneg fun _ _ => by split <;> norm_num) (size_pos m).le
      have h₁ : distribution f i ≤ 1 := by
        apply (div_le_iff₀ (size_pos m)).2
        rw [one_mul, ← card_real]
        calc
          _ ≤ ∑ _ : Cube m, (1 : ℝ) := Finset.sum_le_sum fun x _ => by split <;> norm_num
          _ = _ := by simp
      nlinarith
    _ = L := by simp

private lemma cross_self {m L : ℕ} (f : Cube m → Fin L) : 1/2 ≤ cross f f := by
  unfold cross distribution
  simp_rw [← Finset.sum_div]
  rw [div_div]
  apply (le_div_iff₀ (mul_pos (size_pos m) (size_pos m))).2
  let a := fun x y => if f y ≤ f x then (1 : ℝ) else 0
  change 1 / 2 * (size m * size m) ≤ ∑ x, ∑ y, a x y
  have hs : (∑ x, ∑ y, a x y) = ∑ x, ∑ y, a y x := Finset.sum_comm
  have hb : (∑ _x : Cube m, ∑ _y : Cube m, (1 : ℝ)) ≤
      ∑ x, ∑ y, (a x y + a y x) := by
    gcongr with x _ y _
    rcases le_total (f y) (f x) with h | h <;> simp [a, h] <;> split <;> norm_num
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, card_real] at hb
  linarith

/-- A shortage of rank violations across a split forces a difference between the
two cumulative distributions. The squares of these differences telescope across scales. -/
private lemma cross_energy {m L : ℕ} (f g : Cube m → Fin L) :
    1/4 ≤ cross f g + ∑ i, (distribution f i - distribution g i)^2 := by
  let d : ℝ := ∑ i, (distribution f i - distribution g i)^2
  have h (x : Cube m) : distribution f (f x) ≤ distribution g (f x) + (d + 1/4) := by
    have hh : (distribution f (f x) - distribution g (f x))^2 ≤ d :=
      Finset.single_le_sum (f := fun i => (distribution f i - distribution g i)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
    nlinarith [sq_nonneg (distribution f (f x) - distribution g (f x) - 1/2)]
  have hs : cross f f ≤ cross f g + (d + 1/4) := by
    unfold cross
    calc
      _ ≤ (∑ x, (distribution g (f x) + (d + 1/4))) / size m :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (size_pos m).le
      _ = _ := by
        rw [Finset.sum_add_distrib, add_div]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_real,
          mul_div_cancel_left₀ _ (size_pos m).ne']
  change 1/4 ≤ cross f g + d
  linarith [cross_self f]

private lemma energy_split {m L : ℕ} (f : Cube (m+1) → Fin L) :
    energy f * 4 + (∑ i, (distribution (f ∘ Sum.inl) i -
      distribution (f ∘ Sum.inr) i)^2) =
      2 * (energy (f ∘ Sum.inl) + energy (f ∘ Sum.inr)) := by
  have hd (i : Fin L) : distribution f i =
      (distribution (f ∘ Sum.inl) i + distribution (f ∘ Sum.inr) i) / 2 := by
    unfold distribution
    rw [cube_sum, size_succ]
    simp only [Function.comp_apply]
    ring
  simp only [energy, hd, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma cost_split {m L : ℕ} (f : Cube (m+1) → Fin L) :
    cost f * 2 = cost (f ∘ Sum.inl) + cost (f ∘ Sum.inr) +
      cross (f ∘ Sum.inl) (f ∘ Sum.inr) := by
  unfold cost cross distribution
  rw [cube_sum, size_succ]
  simp_rw [cube_sum (m := m)]
  simp only [weight, ite_self, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_add_distrib]
  have hc : (∑ x : Cube m, ∑ y : Cube m,
      if f (Sum.inr y) ≤ f (Sum.inl x) then (size m)⁻¹ else 0) =
      ∑ x : Cube m, (∑ y : Cube m, if f (Sum.inr y) ≤ f (Sum.inl x)
        then (1 : ℝ) else 0) / size m := by
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro y _
    split <;> simp [one_div]
  rw [hc]
  simp only [Function.comp_apply, ← Finset.sum_div]
  ring

private lemma cost_lower {m L : ℕ} (f : Cube m → Fin L) :
    (m : ℝ) / 8 + 2 * energy f - 2 * L ≤ cost f := by
  induction m with
  | zero => simpa [cost, weight] using (show 2 * energy f - 2 * L ≤ 0 by
      linarith [energy_le f])
  | succ m ih =>
    have hl := ih (f ∘ Sum.inl)
    have hr := ih (f ∘ Sum.inr)
    have he := energy_split f
    have hc := cost_split f
    have hx := cross_energy (f ∘ Sum.inl) (f ∘ Sum.inr)
    push_cast
    linarith

private noncomputable def kernel (m : ℕ) (u v : Fin (2^m)) : ℝ :=
  weight m ((cubeEquiv m).symm u) ((cubeEquiv m).symm v)

private lemma kernel_nonneg (m : ℕ) (u v : Fin (2^m)) : 0 ≤ kernel m u v :=
  weight_nonneg _ _ _

private lemma kernel_support {m : ℕ} {u v : Fin (2^m)} (h : kernel m u v ≠ 0) : u < v := by
  simpa using weight_support m ((cubeEquiv m).symm u) ((cubeEquiv m).symm v) h

private lemma kernel_row (m : ℕ) (u : Fin (2^m)) : (∑ v, kernel m u v) ≤ m := by
  rw [← Fintype.sum_equiv (cubeEquiv m) (weight m ((cubeEquiv m).symm u))
    (kernel m u) (by simp [kernel])]
  exact weight_row _ _

private lemma kernel_col (m : ℕ) (v : Fin (2^m)) : (∑ u, kernel m u v) ≤ m := by
  rw [← Fintype.sum_equiv (cubeEquiv m) (fun u => weight m u ((cubeEquiv m).symm v))
    (fun u => kernel m u v) (by simp [kernel])]
  exact weight_col _ _

private lemma kernel_cost {m L : ℕ} (f : Fin (2^m) → Fin L) :
    (∑ u, ∑ v, if f v ≤ f u then kernel m u v else 0) / size m =
      cost (f ∘ cubeEquiv m) := by
  unfold cost
  congr 1
  symm
  apply Fintype.sum_equiv (cubeEquiv m)
  intro x
  apply Fintype.sum_equiv (cubeEquiv m)
  simp [kernel]

open Classical in
private def Bad {n L : ℕ} (W : Finset (Fin n)) (f : Fin n → Fin L) (u v : Fin n) : Prop :=
  u < v ∧ u ∉ W ∧ v ∉ W ∧ f v ≤ f u

open Classical in
private lemma kernel_bad {m L : ℕ} (hm : 32 * L ≤ m) (W : Finset (Fin (2^m)))
    (hW : (W.card : ℝ) ≤ size m / 128) (f : Fin (2^m) → Fin L) :
    (m : ℝ) * size m / 32 ≤
      ∑ u, ∑ v, if Bad W f u v then kernel m u v else 0 := by
  have hc := cost_lower (f ∘ cubeEquiv m)
  rw [← kernel_cost] at hc
  have hm' : (32 : ℝ) * L ≤ m := by exact_mod_cast hm
  have hl : (m : ℝ) / 16 ≤
      (∑ u, ∑ v, if f v ≤ f u then kernel m u v else 0) / size m := by
    linarith [energy_nonneg (f ∘ cubeEquiv m)]
  have hp := (le_div_iff₀ (size_pos m)).1 hl
  have h₁ :
      (∑ u, ∑ v, if u ∈ W then kernel m u v else 0) ≤ (W.card : ℝ) * m := by
    simp_rw [Finset.sum_ite_irrel, Finset.sum_const_zero, ← Finset.sum_filter]
    simpa using Finset.sum_le_card_nsmul W _ (m : ℝ) (fun x _ => kernel_row m x)
  have h₂ :
      (∑ u, ∑ v, if v ∈ W then kernel m u v else 0) ≤ (W.card : ℝ) * m := by
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_ite_irrel, Finset.sum_const_zero, ← Finset.sum_filter]
    simpa using Finset.sum_le_card_nsmul W _ (m : ℝ) (fun x _ => kernel_col m x)
  have hpoint (u v : Fin (2^m)) : (if f v ≤ f u then kernel m u v else 0) ≤
      (if Bad W f u v then kernel m u v else 0) +
      (if u ∈ W then kernel m u v else 0) + (if v ∈ W then kernel m u v else 0) := by
    have h := kernel_nonneg m u v
    by_cases huv : u < v
    · by_cases hx : u ∈ W <;> by_cases hy : v ∈ W <;> by_cases hf : f v ≤ f u <;>
        simp [Bad, huv, hx, hy, hf, h]
    · have hz : kernel m u v = 0 := not_ne_iff.mp (mt kernel_support huv)
      simp [hz]
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun u _ => Finset.sum_le_sum (s := Finset.univ) (fun v _ => hpoint u v))
  simp only [Finset.sum_add_distrib] at hs
  have hWm := mul_le_mul_of_nonneg_right hW (Nat.cast_nonneg (α := ℝ) m)
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (size_pos m).le]

/-- Diagonal mass represents a slot in which no edge is drawn. -/
private noncomputable def draw (m : ℕ) (u v : Fin (2^m)) : ℝ :=
  kernel m u v / m + if u = v then 1 - (∑ y, kernel m u y) / m else 0

private lemma draw_nonneg {m : ℕ} (hm : 0 < m) (u v : Fin (2^m)) : 0 ≤ draw m u v := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have h : (∑ y, kernel m u y) / m ≤ 1 :=
    (div_le_iff₀ hm').2 (by simpa using kernel_row m u)
  unfold draw
  exact add_nonneg (div_nonneg (kernel_nonneg _ _ _) hm'.le)
    (by split <;> linarith)

private lemma draw_row {m : ℕ} (u : Fin (2^m)) : (∑ v, draw m u v) = 1 := by
  unfold draw
  rw [Finset.sum_add_distrib, Finset.sum_div]
  simp

open Classical in
private lemma draw_bad {m L : ℕ} (hm : 0 < m) (hLm : 32 * L ≤ m)
    (W : Finset (Fin (2^m))) (hW : (W.card : ℝ) ≤ (↑(2 ^ m : ℕ) : ℝ) / 128)
    (f : Fin (2^m) → Fin L) :
    (↑(2 ^ m : ℕ) : ℝ) / 32 ≤ ∑ u, ∑ v, if Bad W f u v then draw m u v else 0 := by
  rw [show (↑(2 ^ m : ℕ) : ℝ) = size m by simp [size]] at hW ⊢
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have he (u v : Fin (2^m)) : (if Bad W f u v then draw m u v else 0) =
      (if Bad W f u v then kernel m u v else 0) / m := by
    by_cases h : Bad W f u v
    · simp [h, draw, ne_of_lt h.1]
    · simp [h]
  simp_rw [he, ← Finset.sum_div]
  apply (le_div_iff₀ hm').2
  simpa [div_eq_mul_inv, mul_right_comm, mul_comm, mul_left_comm] using kernel_bad hLm W hW f

private def Edges {n d : ℕ} (A : Fin n → Fin d → Fin n) : Finset (Fin n × Fin n) :=
  ((Finset.univ : Finset (Fin n × Fin d)).image fun z => (z.1, A z.1 z.2)).filter
    (fun e => e.1 < e.2)

private lemma mem_edges {n d : ℕ} {A : Fin n → Fin d → Fin n} {u v : Fin n} :
    (u, v) ∈ Edges A ↔ u < v ∧ ∃ i, A u i = v := by
  simp [Edges, Prod.exists, and_comm, eq_comm]

private lemma edges_forward {n d : ℕ} (A : Fin n → Fin d → Fin n) : Forward (Edges A) :=
  fun _ _ h => (mem_edges.1 h).1

private lemma edges_card {n d : ℕ} (A : Fin n → Fin d → Fin n) :
    (Edges A).card ≤ n * d := by
  unfold Edges
  exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by simp))

private lemma edges_outdegree {n d : ℕ} (A : Fin n → Fin d → Fin n) (u : Fin n) :
    ((Edges A).filter fun e => e.1 = u).card ≤ d := by
  calc
    _ ≤ (Finset.univ.image fun i : Fin d => (u, A u i)).card := by
      apply Finset.card_le_card
      rintro ⟨x, y⟩ h
      obtain ⟨hxy, rfl⟩ := Finset.mem_filter.1 h
      obtain ⟨i, rfl⟩ := (mem_edges.1 hxy).2
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    _ ≤ d := Finset.card_image_le.trans (by simp)

private def High {n : ℕ} (E : Finset (Fin n × Fin n)) (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun v => k < (E.filter fun e => e.2 = v).card

private def Trim {n : ℕ} (E : Finset (Fin n × Fin n)) (k : ℕ) : Finset (Fin n × Fin n) :=
  E.filter fun e => e.2 ∉ High E k

private lemma high_card {n : ℕ} (E : Finset (Fin n × Fin n)) (k : ℕ) :
    (High E k).card * k ≤ E.card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  calc
    _ = ∑ _v ∈ High E k, k := by simp
    _ ≤ ∑ v ∈ High E k, (E.filter fun e => e.2 = v).card :=
      Finset.sum_le_sum fun v hv => (Finset.mem_filter.1 hv).2.le
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

private lemma trim_degree {n d k : ℕ} (A : Fin n → Fin d → Fin n) (hdk : d ≤ k) :
    DegreeBound (Trim (Edges A) k) k := by
  intro u
  have hsub : Trim (Edges A) k ⊆ Edges A := Finset.filter_subset _ _
  refine ⟨(Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans
    ((edges_outdegree A u).trans hdk), ?_⟩
  by_cases hu : u ∈ High (Edges A) k
  · have he : (Trim (Edges A) k).filter (fun e => e.2 = u) = ∅ := by
      ext e
      simp only [Trim, Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨⟨_, h⟩, rfl⟩
      exact h hu
    simp [he]
  · have hdu : ((Edges A).filter fun e => e.2 = u).card ≤ k := by
      simpa [High] using hu
    exact (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans hdu

private lemma path_trim {n k : ℕ} {E : Finset (Fin n × Fin n)} {W : Finset (Fin n)}
    {p : List (Fin n)} (h : IsPath E (W ∪ High E k) p) : IsPath (Trim E k) W p := by
  refine ⟨h.1, h.2.1, fun v hv hW => h.2.2.1 v hv (Finset.mem_union_left _ hW), ?_⟩
  intro u v huv
  have hv : v ∈ p :=
    List.mem_of_mem_drop (List.of_mem_zip huv).2
  exact Finset.mem_filter.2 ⟨h.2.2.2 u v huv,
    fun hv' => h.2.2.1 v hv (Finset.mem_union_right _ hv')⟩

private lemma chain_zip {α : Type*} (R : α → α → Prop) (p : List α) :
    p.IsChain R ↔ ∀ u v, (u, v) ∈ p.zip (p.drop 1) → R u v := by
  induction p with
  | nil => simp
  | cons a p ih =>
    cases p with
    | nil => simp
    | cons b p =>
      rw [List.isChain_cons_cons, ih]
      change (_ ∧ _) ↔ ∀ u v, (u, v) ∈ (a :: b :: p).zip (b :: p) → R u v
      simp only [List.zip_cons_cons, List.mem_cons]
      constructor
      · rintro ⟨hab, ht⟩ u v (he | h)
        · cases he
          exact hab
        · exact ht u v h
      · intro h
        exact ⟨h a b (Or.inl rfl), fun u v hv => h u v (Or.inr hv)⟩

private lemma path_cons {n : ℕ} {E : Finset (Fin n × Fin n)} (hE : Forward E)
    {W : Finset (Fin n)} {u v : Fin n} {p : List (Fin n)}
    (hu : u ∉ W) (he : (u, v) ∈ E) (hp : IsPath E W (v :: p)) :
    IsPath E W (u :: v :: p) := by
  have hchain : (u :: v :: p).IsChain (fun x y => (x, y) ∈ E) :=
    List.isChain_cons_cons.2 ⟨he, (chain_zip _ _).2 hp.2.2.2⟩
  have hlt : (u :: v :: p).IsChain (· < ·) := hchain.imp (fun {_ _} h => hE _ _ h)
  refine ⟨by simp, hlt.pairwise.nodup, ?_, (chain_zip _ _).1 hchain⟩
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact hu
  · exact hp.2.2.1 x hx

private lemma path_tail {n : ℕ} {E : Finset (Fin n × Fin n)}
    {W : Finset (Fin n)} {u v : Fin n} {p : List (Fin n)}
    (hp : IsPath E W (u :: v :: p)) :
    (u, v) ∈ E ∧ IsPath E W (v :: p) := by
  obtain ⟨he, ht⟩ := List.isChain_cons_cons.1 ((chain_zip _ _).2 hp.2.2.2)
  exact ⟨he, by simp, hp.2.1.of_cons, fun x hx => hp.2.2.1 x (List.mem_cons_of_mem _ hx),
    (chain_zip _ _).1 ht⟩

/-- A chosen outgoing slot per vertex determines the ranks by backward recursion. -/
private def RankEq {n L : ℕ} (W : Finset (Fin n)) (a : Fin n → Fin n) (f : Fin n → Fin L) :
    Prop :=
  ∀ u, (f u).val = if u ∈ W then L - 1 else
    if u < a u ∧ a u ∉ W then (f (a u)).val - 1 else L - 2

private lemma rank_unique {n L : ℕ} {W : Finset (Fin n)} {a : Fin n → Fin n}
    {f g : Fin n → Fin L} (hf : RankEq W a f) (hg : RankEq W a g) : f = g := by
  funext x
  apply Fin.ext
  suffices hh : ∀ t (u : Fin n), n - u.val = t → (f u).val = (g u).val from hh _ _ rfl
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro u hu
    rw [hf u, hg u]
    split
    · rfl
    · split
      · rename_i h
        rw [ih (n - (a u).val) (by have := h.1; have := (a u).isLt; omega) (a u) rfl]
      · rfl

private def Cert {n d : ℕ} (L : ℕ) (A : Fin n → Fin d → Fin n) (W : Finset (Fin n))
    (j : Fin n → Fin d) : Prop :=
  ∃ f : Fin n → Fin L, RankEq W (fun u => A u (j u)) f ∧
    ∀ u i, ¬ Bad W f u (A u i)

private lemma cert_of_short {n d L : ℕ} (A : Fin n → Fin (d+1) → Fin n)
    (W : Finset (Fin n))
    (hshort : ∀ p : List (Fin n), IsPath (Edges A) W p → p.length < L) :
    ∃ j, Cert (L+1) A W j := by
  classical
  let P (u : Fin n) (t : ℕ) := ∃ p : List (Fin n),
    IsPath (Edges A) W (u :: p) ∧ (u :: p).length = t
  let H (u : Fin n) := if u ∈ W then 0 else Nat.findGreatest (P u) L
  have hsingle (u) (hu : u ∉ W) : P u 1 := ⟨[], by simp [IsPath, hu], rfl⟩
  have hspec (u) (hu : u ∉ W) : P u (H u) := by
    have hL := hshort _ (hsingle u hu).choose_spec.1
    rw [(hsingle u hu).choose_spec.2] at hL
    simpa [H, hu] using Nat.findGreatest_spec hL.le (hsingle u hu)
  have hlo (u) (hu : u ∉ W) : 1 ≤ H u := by
    obtain ⟨p, _, hp⟩ := hspec u hu
    simp at hp
    omega
  have hhi (u) (hu : u ∉ W) : H u < L := by
    obtain ⟨p, hp, hlen⟩ := hspec u hu
    simpa [hlen] using hshort _ hp
  have hmax (u) (hu : u ∉ W) (t) (ht : P u t) : t ≤ H u := by
    obtain ⟨p, hp, rfl⟩ := ht
    simpa [H, hu] using Nat.le_findGreatest (P := P u) (hshort _ hp).le ⟨p, hp, rfl⟩
  have hstep {u v} (hu : u ∉ W) (hv : v ∉ W) (he : (u, v) ∈ Edges A) :
      H v + 1 ≤ H u := by
    obtain ⟨p, hp, hlen⟩ := hspec v hv
    exact hmax u hu _ ⟨v :: p, path_cons (edges_forward A) hu he hp, by simp [← hlen]⟩
  let f (u : Fin n) : Fin (L+1) := ⟨L - H u, Nat.lt_succ_of_le (Nat.sub_le ..)⟩
  have hex (u : Fin n) : ∃ j : Fin (d+1),
      (f u).val = if u ∈ W then (L+1) - 1 else
      if u < A u j ∧ A u j ∉ W then (f (A u j)).val - 1 else (L+1) - 2 := by
    by_cases hu : u ∈ W
    · exact ⟨0, by simp [f, H, hu]⟩
    have hpos := hlo u hu
    have hLt := hhi u hu
    by_cases h1 : H u = 1
    · have hno : ¬ (u < A u 0 ∧ A u 0 ∉ W) := fun h =>
        (by have := hstep hu h.2 (mem_edges.2 ⟨h.1, 0, rfl⟩)
            have := hlo _ h.2
            omega)
      exact ⟨0, by simp [f, hu, hno, h1]⟩
    · obtain ⟨p, hp, hlen⟩ := hspec u hu
      cases p with
      | nil => simp at hlen; exact (h1 hlen.symm).elim
      | cons v p =>
        obtain ⟨he, hp'⟩ := path_tail hp
        obtain ⟨huv, i, hi⟩ := mem_edges.1 he
        have hv : v ∉ W := hp'.2.2.1 v (by simp)
        have hle := hstep hu hv he
        have hge := hmax v hv _ ⟨p, hp', rfl⟩
        have hEq : H u = H v + 1 := by simp only [List.length_cons] at hlen hge; omega
        refine ⟨i, ?_⟩
        simp [hu, hi, huv, hv, f]
        omega
  choose j hj using hex
  refine ⟨j, f, hj, ?_⟩
  intro u i h
  have hh := hstep h.2.1 h.2.2.1 (mem_edges.2 ⟨h.1, i, rfl⟩)
  have hru := hhi u h.2.1
  have hrv := hhi (A u i) h.2.2.1
  have hr := h.2.2.2
  change L - H (A u i) ≤ L - H u at hr
  omega

private noncomputable def tableMass {n d : ℕ} (P : Fin n → Fin n → ℝ)
    (A : Fin n → Fin d → Fin n) : ℝ :=
  ∏ u, ∏ i, P u (A u i)

private lemma tableMass_nonneg {n d : ℕ} {P : Fin n → Fin n → ℝ}
    (hP : ∀ u v, 0 ≤ P u v) (A : Fin n → Fin d → Fin n) : 0 ≤ tableMass P A :=
  Finset.prod_nonneg fun u _ => Finset.prod_nonneg fun i _ => hP u (A u i)

private lemma tableMass_sum {n d : ℕ} (P : Fin n → Fin n → ℝ) :
    (∑ A : Fin n → Fin d → Fin n, tableMass P A) = ∏ u, (∑ v, P u v)^d := by
  classical
  unfold tableMass
  rw [← Fintype.prod_sum (fun (u : Fin n) (a : Fin d → Fin n) => ∏ i, P u (a i))]
  apply Finset.prod_congr rfl
  intro u _
  rw [← Fintype.prod_sum (fun (_ : Fin d) (v : Fin n) => P u v)]
  simp

private lemma chooseMass_sum {n : ℕ} {P : Fin n → Fin n → ℝ}
    (hP : ∀ u, ∑ v, P u v = 1) :
    (∑ a : Fin n → Fin n, ∏ u, P u (a u)) = 1 := by
  classical
  rw [← Fintype.prod_sum]
  simp [hP]

private def splitTable {n d : ℕ} (j : Fin n → Fin (d+1)) :
    ((Fin n → Fin n) × (Fin n → Fin d → Fin n)) ≃ (Fin n → Fin (d+1) → Fin n) where
  toFun ab u := Fin.insertNthEquiv (fun _ => Fin n) (j u) (ab.1 u, ab.2 u)
  invFun A := (fun u => A u (j u), fun u i => A u ((j u).succAbove i))
  left_inv ab := by
    rcases ab with ⟨a, b⟩
    apply Prod.ext
    · funext u
      simp
    · funext u i
      simp
  right_inv A := by
    funext u
    exact (Fin.insertNthEquiv (fun _ => Fin n) (j u)).apply_symm_apply (A u)

private lemma splitTable_chosen {n d : ℕ} (j : Fin n → Fin (d+1))
    (a : Fin n → Fin n) (b : Fin n → Fin d → Fin n) (u : Fin n) :
    splitTable j (a, b) u (j u) = a u := by simp [splitTable]

private lemma splitTable_other {n d : ℕ} (j : Fin n → Fin (d+1))
    (a : Fin n → Fin n) (b : Fin n → Fin d → Fin n) (u : Fin n) (i : Fin d) :
    splitTable j (a, b) u ((j u).succAbove i) = b u i := by simp [splitTable]

private lemma splitTable_mass {n d : ℕ} (P : Fin n → Fin n → ℝ) (j : Fin n → Fin (d+1))
    (a : Fin n → Fin n) (b : Fin n → Fin d → Fin n) :
    tableMass P (splitTable j (a, b)) = (∏ u, P u (a u)) * tableMass P b := by
  unfold tableMass
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro u _
  rw [Fin.prod_univ_succAbove _ (j u)]
  simp only [splitTable_chosen, splitTable_other]

open Classical in
/-- The extra slots are mutually independent once the chosen slots are fixed. -/
private lemma clean_mass {n d L : ℕ} {P : Fin n → Fin n → ℝ}
    (hP : ∀ u v, 0 ≤ P u v) (hrow : ∀ u, ∑ v, P u v = 1)
    (W : Finset (Fin n)) (f : Fin n → Fin L)
    (hbad : (n : ℝ) / 32 ≤ ∑ u, ∑ v, if Bad W f u v then P u v else 0) :
    (∑ b : Fin n → Fin d → Fin n, if ∀ u i, ¬ Bad W f u (b u i) then tableMass P b else 0) ≤
      Real.exp (-(d : ℝ) * n / 32) := by
  let Q : Fin n → Fin n → ℝ := fun u v => if Bad W f u v then 0 else P u v
  let p : Fin n → ℝ := fun u => ∑ v, if Bad W f u v then P u v else 0
  have he (b : Fin n → Fin d → Fin n) :
      (if ∀ u i, ¬ Bad W f u (b u i) then tableMass P b else 0) = tableMass Q b := by
    by_cases h : ∀ u i, ¬ Bad W f u (b u i)
    · simp [h, tableMass, Q]
    · push Not at h
      obtain ⟨u, i, hi⟩ := h
      have hz : (∏ i, Q u (b u i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (if_pos hi)
      have hzb : tableMass Q b = 0 := Finset.prod_eq_zero (Finset.mem_univ u) hz
      rw [hzb]
      exact if_neg (fun h => h u i hi)
  have hQ (u : Fin n) : (∑ v, Q u v) = 1 - p u := by
    have hh (v : Fin n) : Q u v + (if Bad W f u v then P u v else 0) = P u v := by
      unfold Q
      split <;> simp_all
    rw [eq_sub_iff_add_eq]
    change (∑ v, Q u v) + (∑ v, if Bad W f u v then P u v else 0) = 1
    rw [← Finset.sum_add_distrib, ← hrow u]
    exact Finset.sum_congr rfl (fun v _ => hh v)
  simp_rw [he]
  rw [tableMass_sum]
  calc
    _ ≤ ∏ u, (Real.exp (-(p u)))^d := by
      apply Finset.prod_le_prod
      · intro u _
        apply pow_nonneg
        exact Finset.sum_nonneg fun v _ => by unfold Q; split <;> simp_all
      · intro u _
        apply pow_le_pow_left₀ (Finset.sum_nonneg fun v _ => by unfold Q; split <;> simp_all)
        rw [hQ]
        linarith [Real.add_one_le_exp (-(p u))]
    _ = Real.exp (-(d : ℝ) * ∑ u, p u) := by
      simp only [← Real.exp_nat_mul, ← Real.exp_sum, mul_neg, ← neg_mul, Finset.mul_sum]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_left hbad (Nat.cast_nonneg (α := ℝ) d)
      change (d : ℝ) * ((n : ℝ) / 32) ≤ (d : ℝ) * ∑ u, p u at hh
      linarith

open Classical in
private lemma cert_mass {n d L : ℕ} {P : Fin n → Fin n → ℝ}
    (hP : ∀ u v, 0 ≤ P u v) (hrow : ∀ u, ∑ v, P u v = 1)
    (W : Finset (Fin n)) (j : Fin n → Fin (d+1))
    (hbad : ∀ f : Fin n → Fin L,
      (n : ℝ) / 32 ≤ ∑ u, ∑ v, if Bad W f u v then P u v else 0) :
    (∑ A : Fin n → Fin (d+1) → Fin n, if Cert L A W j then tableMass P A else 0) ≤
      Real.exp (-(d : ℝ) * n / 32) := by
  let F : (Fin n → Fin (d+1) → Fin n) → ℝ :=
    fun A => if Cert L A W j then tableMass P A else 0
  change (∑ A, F A) ≤ _
  rw [← Fintype.sum_equiv (splitTable j) (fun ab => F (splitTable j ab)) F (fun _ => rfl),
    Fintype.sum_prod_type]
  have h (a : Fin n → Fin n) :
      (∑ b : Fin n → Fin d → Fin n, F (splitTable j (a, b))) ≤
        (∏ u, P u (a u)) * Real.exp (-(d : ℝ) * n / 32) := by
    have ha : 0 ≤ ∏ u, P u (a u) := Finset.prod_nonneg fun u _ => hP _ _
    have hcert (b) (hc : Cert L (splitTable j (a, b)) W j) :
        ∃ f : Fin n → Fin L, RankEq W a f ∧ ∀ u i, ¬ Bad W f u (b u i) := by
      obtain ⟨f, hf, hb⟩ := hc
      refine ⟨f, ?_, ?_⟩
      · simpa only [splitTable_chosen] using hf
      · intro u i
        simpa only [splitTable_other] using hb u ((j u).succAbove i)
    by_cases he : ∃ f : Fin n → Fin L, RankEq W a f
    · obtain ⟨f, hf⟩ := he
      calc
        _ ≤ ∑ b : Fin n → Fin d → Fin n, (∏ u, P u (a u)) *
            (if ∀ u i, ¬ Bad W f u (b u i) then tableMass P b else 0) := by
          apply Finset.sum_le_sum
          intro b _
          by_cases hc : Cert L (splitTable j (a, b)) W j
          · obtain ⟨g, hg, hb⟩ := hcert b hc
            have hh : ∀ u i, ¬ Bad W f u (b u i) := rank_unique hg hf ▸ hb
            simp only [F, if_pos hc, if_pos hh, splitTable_mass, le_refl]
          · simp only [F, if_neg hc]
            exact mul_nonneg ha (by split; exact tableMass_nonneg hP _; exact le_rfl)
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (clean_mass hP hrow W f (hbad f)) ha
    · have hzero (b : Fin n → Fin d → Fin n) : F (splitTable j (a, b)) = 0 :=
        if_neg fun hc => he (Exists.imp (fun _ hf => hf.1) (hcert b hc))
      simp only [hzero, Finset.sum_const_zero]
      exact mul_nonneg ha (Real.exp_nonneg _)
  calc
    _ ≤ _ := Finset.sum_le_sum fun a _ => h a
    _ = _ := by rw [← Finset.sum_mul, chooseMass_sum hrow, one_mul]

open Classical in
/-- The union bound ranges over deletion sets and one chosen slot at every vertex.
For each fixed choice, the remaining slots give the exponential bound. -/
private lemma robust_sample {n L : ℕ} (hn : 0 < n) {P : Fin n → Fin n → ℝ}
    (hP : ∀ u v, 0 ≤ P u v) (hrow : ∀ u, ∑ v, P u v = 1)
    (hbad : ∀ (W : Finset (Fin n)), (W.card : ℝ) ≤ (n : ℝ) / 128 →
      ∀ f : Fin n → Fin L, (n : ℝ) / 32 ≤ ∑ u, ∑ v, if Bad W f u v then P u v else 0) :
    ∃ A : Fin n → Fin (1024+1) → Fin n, ∀ W : Finset (Fin n),
      (W.card : ℝ) ≤ (n : ℝ) / 128 → ∀ j, ¬ Cert L A W j := by
  by_contra! h
  let C := Finset (Fin n) × (Fin n → Fin (1024+1))
  let M (A : Fin n → Fin (1024+1) → Fin n) (z : C) : ℝ :=
    if (z.1.card : ℝ) ≤ (n : ℝ)/128 ∧ Cert L A z.1 z.2 then tableMass P A else 0
  have hcover (A : Fin n → Fin (1024+1) → Fin n) :
      tableMass P A ≤ ∑ z : C, M A z := by
    obtain ⟨W, hW, j, hj⟩ := h A
    refine le_trans (b := M A (W, j)) ?_ ?_
    · simp [M, hW, hj]
    · exact Finset.single_le_sum (f := M A)
        (fun z _ => by unfold M; split; exact tableMass_nonneg hP _; exact le_rfl)
        (Finset.mem_univ _)
  have hb (z : C) : (∑ A, M A z) ≤ Real.exp (-(1024 : ℝ) * n / 32) := by
    by_cases hz : (z.1.card : ℝ) ≤ (n : ℝ)/128
    · simpa [M, hz] using cert_mass hP hrow z.1 z.2 (hbad _ hz)
    · simp [M, hz, Real.exp_nonneg]
  have hc : Fintype.card C = (2 * 1025)^n := by
    simp [C, Fintype.card_finset, Fintype.card_pi, ← mul_pow]
  have htotal : (∑ A : Fin n → Fin (1024+1) → Fin n, tableMass P A) = 1 := by
    rw [tableMass_sum]
    simp [hrow]
  have hsum : (1 : ℝ) ≤ (2050 : ℝ)^n * Real.exp (-(1024 : ℝ) * n / 32) := by
    calc
      _ = ∑ A : Fin n → Fin (1024+1) → Fin n, tableMass P A := htotal.symm
      _ ≤ ∑ A, ∑ z : C, M A z := Finset.sum_le_sum fun A _ => hcover A
      _ = ∑ z : C, ∑ A, M A z := Finset.sum_comm
      _ ≤ ∑ _ : C, Real.exp (-(1024 : ℝ) * n / 32) := Finset.sum_le_sum fun z _ => hb z
      _ = _ := by simp [hc]
  have he : (2050 : ℝ) < Real.exp 32 := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have h12 : (2050 : ℝ) < 2 ^ (12 : ℕ) := by norm_num
    calc
      _ < (2 : ℝ) ^ (12 : ℕ) := h12
      _ ≤ (Real.exp 1)^12 := pow_le_pow_left₀ (by norm_num) he1 _
      _ = Real.exp 12 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ _ := Real.exp_le_exp.mpr (by norm_num)
  have hex : Real.exp (-(1024 : ℝ) * n / 32) = ((Real.exp 32)^n)⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1
    ring
  rw [hex, ← div_eq_mul_inv] at hsum
  have hd : 0 < (Real.exp 32)^n := pow_pos (Real.exp_pos _) _
  have hp := (le_div_iff₀ hd).1 hsum
  have hlt : (2050 : ℝ)^n < (Real.exp 32)^n := pow_lt_pow_left₀ he (by norm_num) hn.ne'
  linarith

/-- Paths avoiding the high-indegree vertices survive trimming every edge into them. -/
private lemma trimmed_counterexample {n L : ℕ} (hn : 0 < n)
    (A : Fin n → Fin (1024+1) → Fin n)
    (hA : ∀ W : Finset (Fin n), (W.card : ℝ) ≤ (n : ℝ) / 128 →
      ∀ j, ¬ Cert (L+1) A W j) :
    ∃ G : Finset (Fin n × Fin n), Forward G ∧ DegreeBound G 262400 ∧
      ¬ ∃ W : Finset (Fin n), (W.card : ℝ) / (n : ℝ) < 1 / 256 ∧
        ∀ p : List (Fin n), IsPath G W p → p.length < L := by
  let E := Edges A
  let G := Trim E 262400
  have hG : Forward G :=
    fun u v huv => edges_forward A u v (Finset.mem_filter.1 huv).1
  refine ⟨G, hG, trim_degree A (by norm_num), ?_⟩
  rintro ⟨W, hW, hshort⟩
  have hK : (High E 262400).card * 262400 ≤ n * 1025 :=
    (high_card E 262400).trans (edges_card A)
  have hKr : ((High E 262400).card : ℝ) * 262400 ≤ (n : ℝ) * 1025 := by
    exact_mod_cast hK
  have hWr := (div_lt_iff₀ (by exact_mod_cast hn : 0 < (n : ℝ))).1 hW
  let U := W ∪ High E 262400
  have hU₀ : (U.card : ℝ) ≤ (W.card : ℝ) + ((High E 262400).card : ℝ) := by
    exact_mod_cast Finset.card_union_le W (High E 262400)
  have hU : (U.card : ℝ) ≤ (n : ℝ) / 128 := by linarith
  obtain ⟨j, hj⟩ := cert_of_short A U (fun p hp => hshort p (path_trim hp))
  exact hA U hU j hj

private lemma counterexample_at (L m : ℕ) (hm : 0 < m) (hLm : 32 * (L+1) ≤ m) :
    ∃ G : Finset (Fin (2^m) × Fin (2^m)), Forward G ∧ DegreeBound G 262400 ∧
      ¬ ∃ W : Finset (Fin (2^m)), (W.card : ℝ) / (↑(2 ^ m : ℕ) : ℝ) < 1 / 256 ∧
        ∀ p : List (Fin (2^m)), IsPath G W p → p.length < L := by
  have hn : 0 < (2:ℕ)^m := pow_pos (by decide) _
  obtain ⟨A, hA⟩ := robust_sample (n := 2^m) (L := L+1) (P := draw m)
    hn (draw_nonneg hm) (draw_row (m := m)) (fun W hW f => draw_bad hm hLm W hW f)
  exact trimmed_counterexample hn A hA

end Mo309293

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_309293.main) := by
  intro h
  obtain ⟨L, hL⟩ := h (1/256 : ℝ) (by norm_num) 262400 (by norm_num)
  let m := 32 * (L+1)
  have hm : 0 < m := Nat.mul_pos (by decide) (Nat.succ_pos L)
  obtain ⟨G, hf, hd, hc⟩ := Mo309293.counterexample_at L m hm (le_refl m)
  exact hc (hL (2^m) (pow_pos (by decide) _) G hf hd)
