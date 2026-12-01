import OMAStatements.S_mo_360487
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OMA.P_mo_360487

open OMA.S_mo_360487 Finset

/-! ### Part 1: Euclidean `norm2` basics -/

private lemma norm2_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ norm2 x :=
  Real.sqrt_nonneg _

private lemma norm2_sq {d : ℕ} (x : Fin d → ℝ) : (norm2 x) ^ 2 = ∑ i : Fin d, (x i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma norm2_neg {d : ℕ} (x : Fin d → ℝ) : norm2 (-x) = norm2 x := by
  unfold norm2
  congr 1
  apply Finset.sum_congr rfl; intro i _; simp

private lemma norm2_sub_comm {d : ℕ} (x y : Fin d → ℝ) : norm2 (x - y) = norm2 (y - x) := by
  have : x - y = -(y - x) := by ext i; simp
  rw [this, norm2_neg]

private lemma norm2_smul {d : ℕ} (c : ℝ) (x : Fin d → ℝ) :
    norm2 (c • x) = |c| * norm2 x := by
  unfold norm2
  have h : (∑ i : Fin d, ((c • x) i) ^ 2) = c ^ 2 * ∑ i : Fin d, (x i) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma norm2_pos_of_ne_zero {d : ℕ} {x : Fin d → ℝ} (hx : x ≠ 0) : 0 < norm2 x := by
  have hex : ∃ i : Fin d, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  rcases hex with ⟨i, hi⟩
  have hsum : 0 < ∑ j : Fin d, (x j) ^ 2 := by
    calc 0 < (x i) ^ 2 := sq_pos_of_ne_zero hi
      _ ≤ ∑ j : Fin d, (x j) ^ 2 :=
          Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  exact Real.sqrt_pos.mpr hsum

private lemma cauchy_schwarz {d : ℕ} (a b : Fin d → ℝ) :
    (∑ i : Fin d, a i * b i) ^ 2 ≤ (∑ i : Fin d, (a i) ^ 2) * (∑ i : Fin d, (b i) ^ 2) := by
  have h0 : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, (a i * b j - a j * b i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : ∀ i j : Fin d, (a i * b j - a j * b i) ^ 2 =
      (a i) ^ 2 * (b j) ^ 2 + (a j) ^ 2 * (b i) ^ 2 - 2 * ((a i * b i) * (a j * b j)) := by
    intro i j; ring
  have hexp : ∑ i : Fin d, ∑ j : Fin d, (a i * b j - a j * b i) ^ 2 =
      2 * ((∑ i : Fin d, (a i) ^ 2) * (∑ i : Fin d, (b i) ^ 2) -
        (∑ i : Fin d, a i * b i) ^ 2) := by
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have s1 : (∑ i : Fin d, ∑ j : Fin d, (a i) ^ 2 * (b j) ^ 2) =
        (∑ i : Fin d, (a i) ^ 2) * (∑ j : Fin d, (b j) ^ 2) := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
    have s2 : (∑ i : Fin d, ∑ j : Fin d, (a j) ^ 2 * (b i) ^ 2) =
        (∑ j : Fin d, (a j) ^ 2) * (∑ i : Fin d, (b i) ^ 2) := by
      rw [Finset.sum_comm, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j _; rw [Finset.mul_sum]
    have s3 : (∑ i : Fin d, ∑ j : Fin d, 2 * ((a i * b i) * (a j * b j))) =
        2 * (∑ i : Fin d, a i * b i) ^ 2 := by
      have hpull : (∑ i : Fin d, ∑ j : Fin d, 2 * ((a i * b i) * (a j * b j))) =
          2 * ∑ i : Fin d, ∑ j : Fin d, (a i * b i) * (a j * b j) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
      rw [hpull, sq, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
    rw [s1, s2, s3]
    ring
  linarith

private lemma dot_le_norm2_mul {d : ℕ} (a b : Fin d → ℝ) :
    ∑ i : Fin d, a i * b i ≤ norm2 a * norm2 b := by
  have hcs := cauchy_schwarz a b
  have hprod : 0 ≤ norm2 a * norm2 b := mul_nonneg (norm2_nonneg a) (norm2_nonneg b)
  have hsq : (∑ i : Fin d, a i * b i) ^ 2 ≤ (norm2 a * norm2 b) ^ 2 := by
    rw [mul_pow, norm2_sq, norm2_sq]
    exact hcs
  nlinarith

private lemma norm2_add_le {d : ℕ} (a b : Fin d → ℝ) :
    norm2 (a + b) ≤ norm2 a + norm2 b := by
  have hnn : 0 ≤ norm2 a + norm2 b := add_nonneg (norm2_nonneg a) (norm2_nonneg b)
  have hsq : (norm2 (a + b)) ^ 2 ≤ (norm2 a + norm2 b) ^ 2 := by
    rw [norm2_sq, add_sq, norm2_sq, norm2_sq]
    have hexp : ∑ i : Fin d, ((a + b) i) ^ 2 =
        (∑ i : Fin d, (a i) ^ 2) + 2 * (∑ i : Fin d, a i * b i) + ∑ i : Fin d, (b i) ^ 2 := by
      have hterm : ∀ i : Fin d, ((a + b) i) ^ 2 = (a i) ^ 2 + 2 * (a i * b i) + (b i) ^ 2 := by
        intro i; simp only [Pi.add_apply]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp]
    linarith [dot_le_norm2_mul a b]
  nlinarith [norm2_nonneg (a + b)]

private lemma norm2_sub_le {d : ℕ} (a b c : Fin d → ℝ) :
    norm2 (a - c) ≤ norm2 (a - b) + norm2 (b - c) := by
  have : a - c = (a - b) + (b - c) := by ext i; simp
  rw [this]
  exact norm2_add_le (a - b) (b - c)

private lemma abs_norm2_sub_le {d : ℕ} (a b : Fin d → ℝ) :
    |norm2 a - norm2 b| ≤ norm2 (a - b) := by
  rw [abs_le]
  have h1 : norm2 a ≤ norm2 b + norm2 (a - b) := by
    have : a = b + (a - b) := by ext i; simp
    conv_lhs => rw [this]
    exact norm2_add_le b (a - b)
  have h2 : norm2 b ≤ norm2 a + norm2 (a - b) := by
    have : b = a + (b - a) := by ext i; simp
    conv_lhs => rw [this]
    rw [← norm2_sub_comm b a]
    exact norm2_add_le a (b - a)
  constructor <;> linarith

/-! ### Part 2: Hypercube containment for `d = 2` -/

private def v2 (a b : ℤ) : Fin 2 → ℤ := fun i => if i = 0 then a else b

private lemma v2_mem (a b : ℤ) (ha : a ∈ ({-1, 0, 1} : Set ℤ)) (hb : b ∈ ({-1, 0, 1} : Set ℤ))
    (i : Fin 2) : v2 a b i ∈ ({-1, 0, 1} : Set ℤ) := by
  fin_cases i <;> simpa [v2] using ‹_›

private lemma v2_ne {a₁ b₁ a₂ b₂ : ℤ} (h : a₁ ≠ a₂ ∨ b₁ ≠ b₂) : v2 a₁ b₁ ≠ v2 a₂ b₂ := by
  intro heq
  rcases h with ha | hb
  · exact ha (by simpa [v2] using congrFun heq 0)
  · exact hb (by simpa [v2] using congrFun heq 1)

private lemma sum_v2_nonneg (a b : ℤ) (ha0 : 0 ≤ a) (ha2 : a ≤ 2) (hb0 : 0 ≤ b) (hb2 : b ≤ 2) :
    v2 a b ∈ subsetSums 2 := by
  have hm0 : (0 : ℤ) ∈ ({-1, 0, 1} : Set ℤ) := by simp
  have hm1 : (1 : ℤ) ∈ ({-1, 0, 1} : Set ℤ) := by simp
  have hmn : (-1 : ℤ) ∈ ({-1, 0, 1} : Set ℤ) := by simp
  have ha : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  have hb : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · refine ⟨∅, by simp, ?_⟩
    ext i; fin_cases i <;> simp [v2]
  · refine ⟨{v2 0 1}, ?_, ?_⟩
    · intro v hv i; rw [Finset.mem_singleton.mp hv]; exact v2_mem 0 1 hm0 hm1 i
    · ext i; fin_cases i <;> simp [v2]
  · refine ⟨{v2 1 1, v2 (-1) 1}, ?_, ?_⟩
    · intro v hv i
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact v2_mem 1 1 hm1 hm1 i
      · rw [Finset.mem_singleton.mp hv']; exact v2_mem (-1) 1 hmn hm1 i
    · rw [Finset.sum_pair (v2_ne (Or.inl (by norm_num)))]
      ext i; fin_cases i <;> simp [v2]
  · refine ⟨{v2 1 0}, ?_, ?_⟩
    · intro v hv i; rw [Finset.mem_singleton.mp hv]; exact v2_mem 1 0 hm1 hm0 i
    · ext i; fin_cases i <;> simp [v2]
  · refine ⟨{v2 1 1}, ?_, ?_⟩
    · intro v hv i; rw [Finset.mem_singleton.mp hv]; exact v2_mem 1 1 hm1 hm1 i
    · ext i; fin_cases i <;> simp [v2]
  · refine ⟨{v2 1 1, v2 0 1}, ?_, ?_⟩
    · intro v hv i
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact v2_mem 1 1 hm1 hm1 i
      · rw [Finset.mem_singleton.mp hv']; exact v2_mem 0 1 hm0 hm1 i
    · rw [Finset.sum_pair (v2_ne (Or.inl (by norm_num)))]
      ext i; fin_cases i <;> simp [v2]
  · refine ⟨{v2 1 1, v2 1 (-1)}, ?_, ?_⟩
    · intro v hv i
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact v2_mem 1 1 hm1 hm1 i
      · rw [Finset.mem_singleton.mp hv']; exact v2_mem 1 (-1) hm1 hmn i
    · rw [Finset.sum_pair (v2_ne (Or.inr (by norm_num)))]
      ext i; fin_cases i <;> simp [v2]
  · refine ⟨{v2 1 1, v2 1 0}, ?_, ?_⟩
    · intro v hv i
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact v2_mem 1 1 hm1 hm1 i
      · rw [Finset.mem_singleton.mp hv']; exact v2_mem 1 0 hm1 hm0 i
    · rw [Finset.sum_pair (v2_ne (Or.inr (by norm_num)))]
      ext i; fin_cases i <;> simp [v2]
  · refine ⟨{v2 1 1, v2 1 0, v2 0 1}, ?_, ?_⟩
    · intro v hv i
      rcases Finset.mem_insert.mp hv with rfl | hv1
      · exact v2_mem 1 1 hm1 hm1 i
      · rcases Finset.mem_insert.mp hv1 with rfl | hv2
        · exact v2_mem 1 0 hm1 hm0 i
        · rw [Finset.mem_singleton.mp hv2]; exact v2_mem 0 1 hm0 hm1 i
    · have h12 : v2 1 1 ∉ ({v2 1 0, v2 0 1} : Finset (Fin 2 → ℤ)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨v2_ne (Or.inr (by norm_num)), v2_ne (Or.inl (by norm_num))⟩
      rw [Finset.sum_insert h12, Finset.sum_pair (v2_ne (Or.inl (by norm_num)))]
      ext i; fin_cases i <;> simp [v2]

private lemma hypercube_d2 (z : Fin 2 → ℤ) (hz : ∀ i : Fin 2, |z i| ≤ 2) :
    z ∈ subsetSums 2 := by
  have hpos := sum_v2_nonneg |z 0| |z 1| (abs_nonneg _) (hz 0) (abs_nonneg _) (hz 1)
  rcases hpos with ⟨T, hTmem, hTsum⟩
  let s : Fin 2 → ℤ := fun i => if 0 ≤ z i then 1 else -1
  let f : (Fin 2 → ℤ) → (Fin 2 → ℤ) := fun v i => s i * v i
  have hf_inj : Function.Injective f := by
    intro u v huv
    ext i
    have hi := congrFun huv i
    simp only [f, s] at hi
    split_ifs at hi <;> omega
  refine ⟨T.image f, ?_, ?_⟩
  · intro w hw i
    rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
    have hv' := hTmem v hv i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv' ⊢
    simp only [f, s]
    split_ifs <;> rcases hv' with h | h | h <;> simp [h]
  · rw [Finset.sum_image (fun u _ v _ h => hf_inj h)]
    ext i
    simp only [Finset.sum_apply, f, ← Finset.mul_sum]
    have hTi : ∑ v ∈ T, v i = v2 |z 0| |z 1| i := by
      have := congrFun hTsum i
      simpa [Finset.sum_apply] using this.symm
    rw [hTi]
    fin_cases i
    · change z 0 = (if 0 ≤ z 0 then 1 else -1) * |z 0|
      split_ifs with h0
      · rw [one_mul, abs_of_nonneg h0]
      · rw [abs_of_neg (lt_of_not_ge h0)]; ring
    · change z 1 = (if 0 ≤ z 1 then 1 else -1) * |z 1|
      split_ifs with h1
      · rw [one_mul, abs_of_nonneg h1]
      · rw [abs_of_neg (lt_of_not_ge h1)]; ring

/-! ### Part 3: Hypercube containment for `d ≥ 3` -/

private def nxt {d : ℕ} (hd : 3 ≤ d) (i : Fin d) : Fin d :=
  ⟨(i.1 + 1) % d, Nat.mod_lt _ (by omega)⟩

private def nxt2 {d : ℕ} (hd : 3 ≤ d) (i : Fin d) : Fin d :=
  ⟨(i.1 + 2) % d, Nat.mod_lt _ (by omega)⟩

private lemma nxt_val {d : ℕ} (hd : 3 ≤ d) (i : Fin d) :
    (nxt hd i).1 = if i.1 + 1 < d then i.1 + 1 else 0 := by
  simp only [nxt]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : i.1 + 1 = d := by omega
    rw [this, Nat.mod_self]

private lemma nxt2_val {d : ℕ} (hd : 3 ≤ d) (i : Fin d) :
    (nxt2 hd i).1 = if i.1 + 2 < d then i.1 + 2 else i.1 + 2 - d := by
  simp only [nxt2]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have h1 : i.1 + 2 = d + (i.1 + 2 - d) := by omega
    have h2 : i.1 + 2 - d < d := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt h2]
    omega

private lemma nxt_ne_self {d : ℕ} (hd : 3 ≤ d) (i : Fin d) : nxt hd i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  rw [nxt_val hd i] at hv
  split_ifs at hv <;> omega

private lemma nxt2_ne_self {d : ℕ} (hd : 3 ≤ d) (i : Fin d) : nxt2 hd i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  rw [nxt2_val hd i] at hv
  split_ifs at hv <;> omega

private lemma nxt2_ne_nxt {d : ℕ} (hd : 3 ≤ d) (i : Fin d) : nxt2 hd i ≠ nxt hd i := by
  intro h
  have hv := congrArg Fin.val h
  rw [nxt2_val hd i, nxt_val hd i] at hv
  split_ifs at hv <;> omega

private lemma nxt_injective {d : ℕ} (hd : 3 ≤ d) : Function.Injective (nxt hd) := by
  intro i j h
  have hv := congrArg Fin.val h
  rw [nxt_val hd i, nxt_val hd j] at hv
  ext
  split_ifs at hv <;> omega

private def ePos {d : ℕ} (i : Fin d) : Fin d → ℤ := fun j => if j = i then 1 else 0

private abbrev FreeIdx {d : ℕ} (hd : 3 ≤ d) (i : Fin d) : Type :=
  {j : Fin d // j ≠ i ∧ j ≠ nxt hd i ∧ j ≠ nxt2 hd i}

private lemma card_freeIdx {d : ℕ} (hd : 3 ≤ d) (i : Fin d) :
    Fintype.card (FreeIdx hd i) = d - 3 := by
  rw [Fintype.card_subtype]
  have hfilt : (Finset.univ.filter fun j : Fin d => j ≠ i ∧ j ≠ nxt hd i ∧ j ≠ nxt2 hd i) =
      ((Finset.univ.erase i).erase (nxt hd i)).erase (nxt2 hd i) := by
    ext j
    simp [and_comm, and_assoc]
  rw [hfilt]
  have h1 : nxt hd i ∈ Finset.univ.erase i :=
    Finset.mem_erase.mpr ⟨nxt_ne_self hd i, Finset.mem_univ _⟩
  have h2 : nxt2 hd i ∈ (Finset.univ.erase i).erase (nxt hd i) :=
    Finset.mem_erase.mpr ⟨nxt2_ne_nxt hd i,
      Finset.mem_erase.mpr ⟨nxt2_ne_self hd i, Finset.mem_univ _⟩⟩
  rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  omega

private def embedHalf {d : ℕ} (hd : 3 ≤ d) (i : Fin d) (f : FreeIdx hd i → Bool) : Fin d → ℤ :=
  fun j =>
    if h1 : j = i then 1
    else if h2 : j = nxt hd i then 0
    else if h3 : j = nxt2 hd i then 1
    else if f ⟨j, h1, h2, h3⟩ then 1 else -1

private lemma embedHalf_injective {d : ℕ} (hd : 3 ≤ d) (i : Fin d) :
    Function.Injective (embedHalf hd i) := by
  intro f g hfg
  funext ⟨j, h1, h2, h3⟩
  have hj := congrFun hfg j
  simp only [embedHalf, h1, h2, h3, ↓reduceDIte] at hj
  cases hf : f ⟨j, h1, h2, h3⟩ <;> cases hg : g ⟨j, h1, h2, h3⟩ <;> simp_all

private def flipVec {d : ℕ} (hd : 3 ≤ d) (i : Fin d) (v : Fin d → ℤ) : Fin d → ℤ :=
  fun j => if j = i then 1 else if j = nxt hd i then 0 else -v j

private lemma hypercube_d3 {d : ℕ} (hd : 3 ≤ d) (z : Fin d → ℤ)
    (hz : ∀ i : Fin d, |z i| ≤ ((2 ^ (d - 2) + 1 : ℕ) : ℤ)) :
    z ∈ subsetSums d := by
  have hbuild : ∀ i : Fin d, ∃ S : Finset (Fin d → ℤ),
      (∀ v ∈ S, ∀ j : Fin d, v j ∈ ({-1, 0, 1} : Set ℤ)) ∧
      (∀ v ∈ S, (v = ePos i ∨ v = -ePos i) ∨
        (v (nxt hd i) = 0 ∧ ∀ j : Fin d, j ≠ nxt hd i → v j ≠ 0)) ∧
      ∑ v ∈ S, v = z i • ePos i := by
    intro i
    let Q : Finset (Fin d → ℤ) := Finset.univ.image (embedHalf hd i)
    have hQ_card : Q.card = 2 ^ (d - 3) := by
      rw [Finset.card_image_of_injective _ (embedHalf_injective hd i), Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, card_freeIdx hd i]
    have hQ_mem : ∀ v ∈ Q, ∀ j : Fin d, v j ∈ ({-1, 0, 1} : Set ℤ) := by
      intro v hv j
      rcases Finset.mem_image.mp hv with ⟨f, _, rfl⟩
      simp only [embedHalf]
      split_ifs <;> simp
    have hQ_i : ∀ v ∈ Q, v i = 1 := by
      intro v hv; rcases Finset.mem_image.mp hv with ⟨f, _, rfl⟩; simp [embedHalf]
    have hQ_nxt : ∀ v ∈ Q, v (nxt hd i) = 0 := by
      intro v hv; rcases Finset.mem_image.mp hv with ⟨f, _, rfl⟩
      simp [embedHalf, nxt_ne_self hd i]
    have hQ_nxt2 : ∀ v ∈ Q, v (nxt2 hd i) = 1 := by
      intro v hv; rcases Finset.mem_image.mp hv with ⟨f, _, rfl⟩
      simp [embedHalf, nxt2_ne_self hd i, nxt2_ne_nxt hd i]
    have hQ_nz : ∀ v ∈ Q, ∀ j : Fin d, j ≠ nxt hd i → v j ≠ 0 := by
      intro v hv j hj
      rcases Finset.mem_image.mp hv with ⟨f, _, rfl⟩
      simp only [embedHalf, hj, ↓reduceDIte]
      split_ifs <;> norm_num
    let c : ℕ := (z i).natAbs
    have hc_le : c ≤ 2 ^ (d - 2) + 1 := by
      have h1 : (c : ℤ) = |z i| := Int.natCast_natAbs (z i)
      have h2 := hz i
      omega
    have hpow : 2 ^ (d - 2) = 2 * 2 ^ (d - 3) := by
      have : d - 2 = (d - 3) + 1 := by omega
      rw [this, pow_succ']
    have hq_le : c / 2 ≤ Q.card := by
      rw [hQ_card]; omega
    rcases Finset.exists_subset_card_eq hq_le with ⟨T, hTQ, hT_card⟩
    let Sflip : Finset (Fin d → ℤ) := T.image (flipVec hd i)
    let Srem : Finset (Fin d → ℤ) := if c % 2 = 1 then {ePos i} else ∅
    let Spos : Finset (Fin d → ℤ) := (T ∪ Sflip) ∪ Srem
    have hflip_inj : Set.InjOn (flipVec hd i) T := by
      intro u hu v hv huv
      ext j
      by_cases h1 : j = i
      · subst h1; rw [hQ_i u (hTQ hu), hQ_i v (hTQ hv)]
      · by_cases h2 : j = nxt hd i
        · subst h2; rw [hQ_nxt u (hTQ hu), hQ_nxt v (hTQ hv)]
        · have hj := congrFun huv j
          simp only [flipVec, h1, h2, ↓reduceIte] at hj
          omega
    have hdisj1 : Disjoint T Sflip := by
      rw [Finset.disjoint_left]
      intro v hvT hvF
      rcases Finset.mem_image.mp hvF with ⟨u, huT, rfl⟩
      have h1 := hQ_nxt2 (flipVec hd i u) (hTQ hvT)
      have h2 : flipVec hd i u (nxt2 hd i) = -1 := by
        simp [flipVec, nxt2_ne_self hd i, nxt2_ne_nxt hd i, hQ_nxt2 u (hTQ huT)]
      omega
    have hdisj2 : Disjoint (T ∪ Sflip) Srem := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      have hve : v = ePos i := by
        simp only [Srem] at hv2
        split_ifs at hv2
        · exact Finset.mem_singleton.mp hv2
        · exact absurd hv2 (Finset.notMem_empty v)
      subst hve
      have hzero : ePos i (nxt2 hd i) = 0 := by simp [ePos, nxt2_ne_self hd i]
      rcases Finset.mem_union.mp hv1 with hvT | hvF
      · exact absurd hzero (hQ_nz (ePos i) (hTQ hvT) (nxt2 hd i) (nxt2_ne_nxt hd i))
      · rcases Finset.mem_image.mp hvF with ⟨u, huT, hu_eq⟩
        have hval : flipVec hd i u (nxt2 hd i) = -1 := by
          simp [flipVec, nxt2_ne_self hd i, nxt2_ne_nxt hd i, hQ_nxt2 u (hTQ huT)]
        rw [hu_eq] at hval
        omega
    have hpair_sum : ∀ u ∈ T, u + flipVec hd i u = (2 : ℤ) • ePos i := by
      intro u hu
      ext j
      simp only [Pi.add_apply, flipVec, ePos, Pi.smul_apply, smul_eq_mul]
      by_cases h1 : j = i
      · subst h1; simp [hQ_i u (hTQ hu)]
      · by_cases h2 : j = nxt hd i
        · subst h2; simp [h1, hQ_nxt u (hTQ hu)]
        · simp [h1, h2]
    have hSpos_sum : ∑ v ∈ Spos, v = (c : ℤ) • ePos i := by
      simp only [Spos]
      rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1,
        Finset.sum_image (fun u hu v hv h => hflip_inj hu hv h),
        ← Finset.sum_add_distrib]
      have hT_sum : ∑ u ∈ T, (u + flipVec hd i u) = ((2 * (c / 2) : ℕ) : ℤ) • ePos i := by
        rw [Finset.sum_congr rfl hpair_sum, Finset.sum_const, hT_card, ← natCast_zsmul, smul_smul]
        congr 1
        push_cast
        ring
      have hrem_sum : ∑ v ∈ Srem, v = ((c % 2 : ℕ) : ℤ) • ePos i := by
        simp only [Srem]
        have hmod : c % 2 = 0 ∨ c % 2 = 1 := Nat.mod_two_eq_zero_or_one c
        rcases hmod with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [hT_sum, hrem_sum, ← add_smul]
      congr 1
      have hdiv : 2 * (c / 2) + c % 2 = c := Nat.div_add_mod c 2
      omega
    have hSpos_mem : ∀ v ∈ Spos, ∀ j : Fin d, v j ∈ ({-1, 0, 1} : Set ℤ) := by
      intro v hv j
      rcases Finset.mem_union.mp hv with hv1 | hv2
      · rcases Finset.mem_union.mp hv1 with hvT | hvF
        · exact hQ_mem v (hTQ hvT) j
        · rcases Finset.mem_image.mp hvF with ⟨u, huT, rfl⟩
          have hu' := hQ_mem u (hTQ huT) j
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu' ⊢
          simp only [flipVec]
          split_ifs
          · right; right; rfl
          · right; left; rfl
          · rcases hu' with h | h | h <;> simp [h]
      · simp only [Srem] at hv2
        split_ifs at hv2
        · rw [Finset.mem_singleton.mp hv2]; simp only [ePos]; split_ifs <;> simp
        · exact absurd hv2 (Finset.notMem_empty v)
    have hSpos_shape : ∀ v ∈ Spos, (v = ePos i ∨ v = -ePos i) ∨
        (v (nxt hd i) = 0 ∧ ∀ j : Fin d, j ≠ nxt hd i → v j ≠ 0) := by
      intro v hv
      rcases Finset.mem_union.mp hv with hv1 | hv2
      · rcases Finset.mem_union.mp hv1 with hvT | hvF
        · exact Or.inr ⟨hQ_nxt v (hTQ hvT), hQ_nz v (hTQ hvT)⟩
        · rcases Finset.mem_image.mp hvF with ⟨u, huT, rfl⟩
          right
          refine ⟨by simp [flipVec, nxt_ne_self hd i], fun j hj => ?_⟩
          simp only [flipVec, hj, ↓reduceIte]
          split_ifs
          · norm_num
          · exact neg_ne_zero.mpr (hQ_nz u (hTQ huT) j hj)
      · left; left
        simp only [Srem] at hv2
        split_ifs at hv2
        · exact Finset.mem_singleton.mp hv2
        · exact absurd hv2 (Finset.notMem_empty v)
    by_cases hzi : 0 ≤ z i
    · refine ⟨Spos, hSpos_mem, hSpos_shape, ?_⟩
      rw [hSpos_sum]
      congr 1
      have : (c : ℤ) = |z i| := Int.natCast_natAbs (z i)
      rw [this, abs_of_nonneg hzi]
    · refine ⟨Spos.image Neg.neg, ?_, ?_, ?_⟩
      · intro v hv j
        rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
        have hu' := hSpos_mem u hu j
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Pi.neg_apply] at hu' ⊢
        rcases hu' with h | h | h <;> simp [h]
      · intro v hv
        rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
        rcases hSpos_shape u hu with (rfl | rfl) | ⟨h0, hnz⟩
        · exact Or.inl (Or.inr rfl)
        · exact Or.inl (Or.inl (neg_neg _))
        · exact Or.inr ⟨by simp [h0], fun j hj => neg_ne_zero.mpr (hnz j hj)⟩
      · rw [Finset.sum_image (fun u _ v _ h => neg_injective h), Finset.sum_neg_distrib,
          hSpos_sum, ← neg_smul]
        congr 1
        push Not at hzi
        have : (c : ℤ) = |z i| := Int.natCast_natAbs (z i)
        rw [this, abs_of_neg hzi, neg_neg]
  choose S hS_mem hS_shape hS_sum using hbuild
  have hdisj : Set.PairwiseDisjoint (Set.univ : Set (Fin d)) S := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hvi hvj
    have hsi := hS_shape i v hvi
    have hsj := hS_shape j v hvj
    rcases hsi with (rfl | rfl) | ⟨hi0, hinz⟩ <;>
      rcases hsj with (h | h) | ⟨hj0, hjnz⟩
    · have hi := congrFun h i
      simp [ePos, hij] at hi
    · have hi := congrFun h i
      simp [ePos, hij] at hi
    · by_cases h1 : nxt hd i = nxt hd j
      · exact hij (nxt_injective hd h1)
      · have := hjnz (nxt hd i) h1
        simp [ePos, nxt_ne_self hd i] at this
    · have hi := congrFun h i
      simp [ePos, hij] at hi
    · have hi := congrFun h i
      simp [ePos, hij] at hi
    · by_cases h1 : nxt hd i = nxt hd j
      · exact hij (nxt_injective hd h1)
      · have := hjnz (nxt hd i) h1
        simp [ePos, nxt_ne_self hd i] at this
    · by_cases h1 : nxt hd j = nxt hd i
      · exact hij (nxt_injective hd h1).symm
      · have := hinz (nxt hd j) h1
        rw [h] at this
        simp [ePos, nxt_ne_self hd j] at this
    · by_cases h1 : nxt hd j = nxt hd i
      · exact hij (nxt_injective hd h1).symm
      · have := hinz (nxt hd j) h1
        rw [h] at this
        simp [ePos, nxt_ne_self hd j] at this
    · by_cases h1 : nxt hd i = nxt hd j
      · exact hij (nxt_injective hd h1)
      · exact hjnz (nxt hd i) h1 hi0
  refine ⟨Finset.univ.biUnion S, ?_, ?_⟩
  · intro v hv k
    rcases Finset.mem_biUnion.mp hv with ⟨i, _, hvi⟩
    exact hS_mem i v hvi k
  · rw [Finset.sum_biUnion (fun i _ j _ hij => hdisj (Set.mem_univ i) (Set.mem_univ j) hij)]
    simp_rw [hS_sum]
    ext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ePos, mul_ite, mul_one, mul_zero]
    simp

private lemma claim1 {d : ℕ} (hd : 2 ≤ d) (z : Fin d → ℤ)
    (hz : ∀ i : Fin d, |z i| ≤ ((2 ^ (d - 2) + 1 : ℕ) : ℤ)) :
    z ∈ subsetSums d := by
  by_cases hd2 : d = 2
  · subst hd2
    exact hypercube_d2 z (by simpa using hz)
  · exact hypercube_d3 (by omega) z hz

/-! ### Part 4: `ε`-net covering radius and maximal isolation bounds -/

private lemma nat_lt_pow_add_one_sq (n : ℕ) : n + 2 < (2 ^ n + 1) ^ 2 := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    have hsq : (2 ^ (k + 1) + 1) ^ 2 = (2 * 2 ^ k + 1) ^ 2 := by rw [pow_succ' 2 k]
    rw [hsq]
    nlinarith

private lemma sqrt_d_lt_M {d : ℕ} (hd : 2 ≤ d) :
    Real.sqrt (d : ℝ) < ((2 ^ (d - 2) + 1 : ℕ) : ℝ) := by
  have hnat : d < (2 ^ (d - 2) + 1) ^ 2 := by
    have h := nat_lt_pow_add_one_sq (d - 2)
    have : d - 2 + 2 = d := by omega
    rwa [this] at h
  have hreal : (d : ℝ) < (((2 ^ (d - 2) + 1 : ℕ) : ℝ)) ^ 2 := by
    exact_mod_cast hnat
  have hM : (0 : ℝ) ≤ ((2 ^ (d - 2) + 1 : ℕ) : ℝ) := by positivity
  calc Real.sqrt (d : ℝ) < Real.sqrt ((((2 ^ (d - 2) + 1 : ℕ) : ℝ)) ^ 2) :=
        Real.sqrt_lt_sqrt (by positivity) hreal
    _ = ((2 ^ (d - 2) + 1 : ℕ) : ℝ) := Real.sqrt_sq hM

private lemma claim2 {d : ℕ} (hd : 2 ≤ d) (x : Fin d → ℝ) (hx : norm2 x = 1) :
    ∃ u ∈ Vsum d, norm2 (x - u) ≤ Real.sqrt (d : ℝ) / ((2 ^ (d - 2) + 1 : ℕ) : ℝ) := by
  let M : ℕ := 2 ^ (d - 2) + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hM_gt : Real.sqrt (d : ℝ) < (M : ℝ) := sqrt_d_lt_M hd
  let z : Fin d → ℤ := fun i => ⌊(M : ℝ) * x i + 1 / 2⌋
  have hxi_le : ∀ i : Fin d, |x i| ≤ 1 := by
    intro i
    have hsq : (x i) ^ 2 ≤ 1 := by
      calc (x i) ^ 2 ≤ ∑ j : Fin d, (x j) ^ 2 :=
            Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
        _ = (norm2 x) ^ 2 := (norm2_sq x).symm
        _ = 1 := by rw [hx]; norm_num
    nlinarith [sq_abs (x i), abs_nonneg (x i)]
  have hz_err : ∀ i : Fin d, |(z i : ℝ) - (M : ℝ) * x i| ≤ 1 / 2 := by
    intro i
    have h1 : (z i : ℝ) ≤ (M : ℝ) * x i + 1 / 2 := Int.floor_le _
    have h2 : (M : ℝ) * x i + 1 / 2 < (z i : ℝ) + 1 := Int.lt_floor_add_one _
    rw [abs_le]
    constructor <;> linarith
  have hz_bound : ∀ i : Fin d, |z i| ≤ (M : ℤ) := by
    intro i
    have h1 : |(z i : ℝ) - (M : ℝ) * x i| ≤ 1 / 2 := hz_err i
    have h2 : |(M : ℝ) * x i| ≤ (M : ℝ) := by
      rw [abs_mul, abs_of_pos hM_pos]
      nlinarith [hxi_le i]
    have h3 : |(z i : ℝ)| ≤ (M : ℝ) + 1 / 2 := by
      calc |(z i : ℝ)| = |((z i : ℝ) - (M : ℝ) * x i) + (M : ℝ) * x i| := by ring_nf
        _ ≤ |(z i : ℝ) - (M : ℝ) * x i| + |(M : ℝ) * x i| := abs_add_le _ _
        _ ≤ 1 / 2 + (M : ℝ) := add_le_add h1 h2
        _ = (M : ℝ) + 1 / 2 := by ring
    have h4 : ((|z i| : ℤ) : ℝ) < (((M : ℤ) + 1 : ℤ) : ℝ) := by
      rw [Int.cast_abs]
      push_cast
      linarith
    have h5 : |z i| < (M : ℤ) + 1 := by exact_mod_cast h4
    omega
  have hz_mem : z ∈ subsetSums d := claim1 hd z hz_bound
  let zR : Fin d → ℝ := fun i => (z i : ℝ)
  have herr_norm : norm2 (zR - (M : ℝ) • x) ≤ Real.sqrt (d : ℝ) / 2 := by
    have hsum : ∑ i : Fin d, ((zR - (M : ℝ) • x) i) ^ 2 ≤ (d : ℝ) / 4 := by
      have hterm : ∀ i : Fin d, ((zR - (M : ℝ) • x) i) ^ 2 ≤ 1 / 4 := by
        intro i
        have h := hz_err i
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, zR]
        nlinarith [sq_abs ((z i : ℝ) - (M : ℝ) * x i), abs_nonneg ((z i : ℝ) - (M : ℝ) * x i)]
      calc ∑ i : Fin d, ((zR - (M : ℝ) • x) i) ^ 2
          ≤ ∑ _i : Fin d, (1 / 4 : ℝ) := Finset.sum_le_sum fun i _ => hterm i
        _ = (d : ℝ) / 4 := by simp [div_eq_mul_inv]
    calc norm2 (zR - (M : ℝ) • x)
        ≤ Real.sqrt ((d : ℝ) / 4) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt (d : ℝ) / 2 := by
          rw [Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
  have hMx_norm : norm2 ((M : ℝ) • x) = (M : ℝ) := by
    rw [norm2_smul, abs_of_pos hM_pos, hx, mul_one]
  have hzR_pos : 0 < norm2 zR := by
    have hrev := abs_norm2_sub_le zR ((M : ℝ) • x)
    rw [hMx_norm, abs_le] at hrev
    linarith
  have hz_ne : z ≠ 0 := by
    intro h0
    have : zR = 0 := by ext i; simp [zR, h0]
    rw [this] at hzR_pos
    simp [norm2] at hzR_pos
  let u : Fin d → ℝ := fun i => zR i / norm2 zR
  have hu_mem : u ∈ Vsum d := ⟨z, hz_mem, hz_ne, fun _ => rfl⟩
  refine ⟨u, hu_mem, ?_⟩
  rw [norm2_sub_comm]
  have hdecomp : u - x = (1 / norm2 zR - 1 / (M : ℝ)) • zR + (1 / (M : ℝ)) • (zR - (M : ℝ) • x) := by
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, u]
    field_simp [ne_of_gt hM_pos, ne_of_gt hzR_pos]
    ring
  rw [hdecomp]
  have htri := norm2_add_le ((1 / norm2 zR - 1 / (M : ℝ)) • zR)
    ((1 / (M : ℝ)) • (zR - (M : ℝ) • x))
  have ht1 : norm2 ((1 / norm2 zR - 1 / (M : ℝ)) • zR) ≤
      norm2 (zR - (M : ℝ) • x) / (M : ℝ) := by
    rw [norm2_smul]
    have heq : |1 / norm2 zR - 1 / (M : ℝ)| * norm2 zR = |norm2 zR - (M : ℝ)| / (M : ℝ) := by
      have hsub : 1 / norm2 zR - 1 / (M : ℝ) = -(norm2 zR - (M : ℝ)) / (norm2 zR * (M : ℝ)) := by
        field_simp [ne_of_gt hM_pos, ne_of_gt hzR_pos]; ring
      rw [hsub, abs_div, abs_neg, abs_mul, abs_of_pos hzR_pos, abs_of_pos hM_pos]
      field_simp [ne_of_gt hM_pos, ne_of_gt hzR_pos]
    rw [heq]
    have hrev := abs_norm2_sub_le zR ((M : ℝ) • x)
    rw [hMx_norm] at hrev
    exact div_le_div_of_nonneg_right hrev (le_of_lt hM_pos)
  have ht2 : norm2 ((1 / (M : ℝ)) • (zR - (M : ℝ) • x)) =
      norm2 (zR - (M : ℝ) • x) / (M : ℝ) := by
    rw [norm2_smul, abs_of_pos (one_div_pos.mpr hM_pos), one_div, inv_mul_eq_div]
  calc norm2 ((1 / norm2 zR - 1 / (M : ℝ)) • zR + (1 / (M : ℝ)) • (zR - (M : ℝ) • x))
      ≤ norm2 ((1 / norm2 zR - 1 / (M : ℝ)) • zR) +
          norm2 ((1 / (M : ℝ)) • (zR - (M : ℝ) • x)) := htri
    _ ≤ norm2 (zR - (M : ℝ) • x) / (M : ℝ) + norm2 (zR - (M : ℝ) • x) / (M : ℝ) := by
          linarith
    _ = 2 * norm2 (zR - (M : ℝ) • x) / (M : ℝ) := by ring
    _ ≤ 2 * (Real.sqrt (d : ℝ) / 2) / (M : ℝ) := by
          exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hM_pos)
    _ = Real.sqrt (d : ℝ) / (M : ℝ) := by ring

private lemma norm2_eq_one_of_mem_Vsum {d : ℕ} {u : Fin d → ℝ} (hu : u ∈ Vsum d) :
    norm2 u = 1 := by
  rcases hu with ⟨z, _, hz_ne, hu_eq⟩
  let zR : Fin d → ℝ := fun j => (z j : ℝ)
  have hzR_ne : zR ≠ 0 := by
    intro h0
    apply hz_ne
    ext j
    have := congrFun h0 j
    simp only [zR, Pi.zero_apply, Int.cast_eq_zero] at this
    exact this
  have hnz : 0 < norm2 zR := norm2_pos_of_ne_zero hzR_ne
  have hu_smul : u = (1 / norm2 zR) • zR := by
    ext i; simp only [Pi.smul_apply, smul_eq_mul, hu_eq i, zR]; ring
  rw [hu_smul, norm2_smul, abs_of_pos (one_div_pos.mpr hnz), one_div, inv_mul_cancel₀ (ne_of_gt hnz)]

private lemma exists_orth_unit {d : ℕ} (hd : 2 ≤ d) (u : Fin d → ℝ) :
    ∃ w : Fin d → ℝ, norm2 w = 1 ∧ ∑ i : Fin d, u i * w i = 0 := by
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  by_cases hz : u i0 = 0 ∧ u i1 = 0
  · refine ⟨fun j => if j = i0 then 1 else 0, ?_, ?_⟩
    · unfold norm2
      have : ∑ j : Fin d, (if j = i0 then (1 : ℝ) else 0) ^ 2 = 1 := by
        rw [Finset.sum_eq_single i0] <;> simp
      rw [this, Real.sqrt_one]
    · rw [Finset.sum_eq_single i0]
      · simp [hz.1]
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ i0) h
  · have hpos : 0 < (u i0) ^ 2 + (u i1) ^ 2 := by
      by_cases h0 : u i0 = 0
      · have h1 : u i1 ≠ 0 := fun h1 => hz ⟨h0, h1⟩
        have := sq_pos_of_ne_zero h1
        nlinarith [sq_nonneg (u i0)]
      · have := sq_pos_of_ne_zero h0
        nlinarith [sq_nonneg (u i1)]
    let s : ℝ := Real.sqrt ((u i0) ^ 2 + (u i1) ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
    have hs_sq : s ^ 2 = (u i0) ^ 2 + (u i1) ^ 2 := Real.sq_sqrt (le_of_lt hpos)
    let w : Fin d → ℝ := fun j => if j = i0 then -u i1 / s else if j = i1 then u i0 / s else 0
    refine ⟨w, ?_, ?_⟩
    · unfold norm2
      have hsum : ∑ j : Fin d, (w j) ^ 2 = 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
        have hi1_mem : i1 ∈ Finset.univ.erase i0 :=
          Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩
        rw [← Finset.add_sum_erase _ _ hi1_mem]
        have hrest : ∑ j ∈ (Finset.univ.erase i0).erase i1, (w j) ^ 2 = 0 := by
          apply Finset.sum_eq_zero; intro j hj
          have hj1 : j ≠ i1 := (Finset.mem_erase.mp hj).1
          have hj0 : j ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          simp [w, hj0, hj1]
        rw [hrest, add_zero]
        simp only [w, ↓reduceIte, h01.symm]
        field_simp [ne_of_gt hs_pos]
        nlinarith [hs_sq]
      rw [hsum, Real.sqrt_one]
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      have hi1_mem : i1 ∈ Finset.univ.erase i0 :=
        Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩
      rw [← Finset.add_sum_erase _ _ hi1_mem]
      have hrest : ∑ j ∈ (Finset.univ.erase i0).erase i1, u j * w j = 0 := by
        apply Finset.sum_eq_zero; intro j hj
        have hj1 : j ≠ i1 := (Finset.mem_erase.mp hj).1
        have hj0 : j ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp [w, hj0, hj1]
      rw [hrest, add_zero]
      simp only [w, ↓reduceIte, h01.symm]
      ring

private lemma claim3 {d : ℕ} (hd : 2 ≤ d) (u : Fin d → ℝ) (hu : u ∈ Vsum d) :
    ∃ u' ∈ Vsum d, u' ≠ u ∧
      norm2 (u - u') ≤ 3 * Real.sqrt (d : ℝ) / ((2 ^ (d - 2) + 1 : ℕ) : ℝ) := by
  let M : ℕ := 2 ^ (d - 2) + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hsqd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hsqd_lt : Real.sqrt (d : ℝ) < (M : ℝ) := sqrt_d_lt_M hd
  have hu_norm : norm2 u = 1 := norm2_eq_one_of_mem_Vsum hu
  rcases exists_orth_unit hd u with ⟨w, hw_norm, huw⟩
  let δ : ℝ := 2 * Real.sqrt (d : ℝ) / (M : ℝ)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt2 : δ < 2 := by
    dsimp [δ]
    rw [div_lt_iff₀ hM_pos]
    linarith
  let α : ℝ := 1 - δ ^ 2 / 2
  have hα_sq : 1 - α ^ 2 = δ ^ 2 * (1 - δ ^ 2 / 4) := by dsimp [α]; ring
  have h1mα2 : 0 ≤ 1 - α ^ 2 := by
    rw [hα_sq]
    have : δ ^ 2 < 4 := by nlinarith
    nlinarith [sq_nonneg δ]
  let β : ℝ := Real.sqrt (1 - α ^ 2)
  have hβ_sq : β ^ 2 = 1 - α ^ 2 := Real.sq_sqrt h1mα2
  let x : Fin d → ℝ := fun j => α * u j + β * w j
  have hx_norm : norm2 x = 1 := by
    unfold norm2
    have hsum : ∑ j : Fin d, (x j) ^ 2 = 1 := by
      have hterm : ∀ j : Fin d, (x j) ^ 2 =
          α ^ 2 * (u j) ^ 2 + 2 * α * β * (u j * w j) + β ^ 2 * (w j) ^ 2 := by
        intro j; dsimp [x]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hu2 : ∑ j : Fin d, (u j) ^ 2 = 1 := by rw [← norm2_sq, hu_norm]; norm_num
      have hw2 : ∑ j : Fin d, (w j) ^ 2 = 1 := by rw [← norm2_sq, hw_norm]; norm_num
      rw [hu2, hw2, huw]
      nlinarith [hβ_sq]
    rw [hsum, Real.sqrt_one]
  have hxu_dist : norm2 (x - u) = δ := by
    unfold norm2
    have hsum : ∑ j : Fin d, ((x - u) j) ^ 2 = δ ^ 2 := by
      have hterm : ∀ j : Fin d, ((x - u) j) ^ 2 =
          (α - 1) ^ 2 * (u j) ^ 2 + 2 * (α - 1) * β * (u j * w j) + β ^ 2 * (w j) ^ 2 := by
        intro j; simp only [Pi.sub_apply, x]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hu2 : ∑ j : Fin d, (u j) ^ 2 = 1 := by rw [← norm2_sq, hu_norm]; norm_num
      have hw2 : ∑ j : Fin d, (w j) ^ 2 = 1 := by rw [← norm2_sq, hw_norm]; norm_num
      rw [hu2, hw2, huw]
      have hα_def : α = 1 - δ ^ 2 / 2 := rfl
      nlinarith [hβ_sq, hα_def]
    rw [hsum, Real.sqrt_sq (le_of_lt hδ_pos)]
  rcases claim2 hd x hx_norm with ⟨u', hu'_mem, hxu'⟩
  refine ⟨u', hu'_mem, ?_, ?_⟩
  · intro heq
    subst heq
    have hle : δ ≤ Real.sqrt (d : ℝ) / (M : ℝ) := by
      rw [← hxu_dist]
      exact hxu'
    have hpos_eps : 0 < Real.sqrt (d : ℝ) / (M : ℝ) := div_pos hsqd_pos hM_pos
    dsimp only [δ] at hle
    rw [mul_div_assoc] at hle
    linarith
  · calc norm2 (u - u')
        ≤ norm2 (u - x) + norm2 (x - u') := norm2_sub_le u x u'
      _ = norm2 (x - u) + norm2 (x - u') := by rw [norm2_sub_comm u x]
      _ ≤ 2 * Real.sqrt (d : ℝ) / (M : ℝ) + Real.sqrt (d : ℝ) / (M : ℝ) := by
            rw [hxu_dist]; linarith
      _ = 3 * Real.sqrt (d : ℝ) / (M : ℝ) := by ring

/-! ### Part 5: Sharp coordinate bounding box `|z i| ≤ 3^(d - 1)` and attainment -/

private def fin3ToInt (a : Fin 3) : ℤ := (a.1 : ℤ) - 1

private lemma fin3ToInt_inj : Function.Injective fin3ToInt := by
  intro a b h
  simp only [fin3ToInt] at h
  ext
  omega

private lemma fin3ToInt_mem (a : Fin 3) : fin3ToInt a ∈ ({-1, 0, 1} : Set ℤ) := by
  fin_cases a <;> simp [fin3ToInt]

private lemma mem_range_fin3ToInt {x : ℤ} (hx : x ∈ ({-1, 0, 1} : Set ℤ)) :
    ∃ a : Fin 3, fin3ToInt a = x := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨0, by norm_num [fin3ToInt]⟩
  · exact ⟨1, by norm_num [fin3ToInt]⟩
  · exact ⟨2, by norm_num [fin3ToInt]⟩

private def sliceEmbed {d : ℕ} (i : Fin d) (c : ℤ) (f : {j : Fin d // j ≠ i} → Fin 3) :
    Fin d → ℤ :=
  fun j => if h : j = i then c else fin3ToInt (f ⟨j, h⟩)

private lemma sliceEmbed_inj {d : ℕ} (i : Fin d) (c : ℤ) :
    Function.Injective (sliceEmbed i c) := by
  intro f g hfg
  funext ⟨j, hj⟩
  have h := congrFun hfg j
  simp only [sliceEmbed, hj, ↓reduceDIte] at h
  exact fin3ToInt_inj h

private def sliceFinset {d : ℕ} (i : Fin d) (c : ℤ) : Finset (Fin d → ℤ) :=
  Finset.univ.image (sliceEmbed i c)

private lemma card_sliceFinset {d : ℕ} (i : Fin d) (c : ℤ) :
    (sliceFinset i c).card = 3 ^ (d - 1) := by
  unfold sliceFinset
  rw [Finset.card_image_of_injective _ (sliceEmbed_inj i c), Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin]
  have hcard : Fintype.card {j : Fin d // j ≠ i} = d - 1 := by
    rw [Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun j : Fin d => j ≠ i) = Finset.univ.erase i := by
      ext j; simp
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  rw [hcard]

private lemma mem_sliceFinset {d : ℕ} {i : Fin d} {c : ℤ} {v : Fin d → ℤ}
    (hvi : v i = c) (hv : ∀ j : Fin d, v j ∈ ({-1, 0, 1} : Set ℤ)) :
    v ∈ sliceFinset i c := by
  have hchoose : ∀ x : {j : Fin d // j ≠ i}, ∃ a : Fin 3, fin3ToInt a = v x.1 :=
    fun x => mem_range_fin3ToInt (hv x.1)
  choose f hf using hchoose
  refine Finset.mem_image.mpr ⟨f, Finset.mem_univ f, ?_⟩
  ext j
  by_cases hj : j = i
  · subst hj; simp [sliceEmbed, hvi]
  · simp [sliceEmbed, hj, hf ⟨j, hj⟩]

private lemma claim4 {d : ℕ} (z : Fin d → ℤ) (hz : z ∈ subsetSums d) (i : Fin d) :
    |z i| ≤ ((3 ^ (d - 1) : ℕ) : ℤ) := by
  rcases hz with ⟨S, hS_mem, rfl⟩
  let P : Finset (Fin d → ℤ) := S.filter fun v => v i = 1
  let N : Finset (Fin d → ℤ) := S.filter fun v => v i = -1
  have hP_sub : P ⊆ sliceFinset i 1 := by
    intro v hv
    have hv' := Finset.mem_filter.mp hv
    exact mem_sliceFinset hv'.2 (hS_mem v hv'.1)
  have hN_sub : N ⊆ sliceFinset i (-1) := by
    intro v hv
    have hv' := Finset.mem_filter.mp hv
    exact mem_sliceFinset hv'.2 (hS_mem v hv'.1)
  have hP_card : P.card ≤ 3 ^ (d - 1) := by
    calc P.card ≤ (sliceFinset i 1).card := Finset.card_le_card hP_sub
      _ = 3 ^ (d - 1) := card_sliceFinset i 1
  have hN_card : N.card ≤ 3 ^ (d - 1) := by
    calc N.card ≤ (sliceFinset i (-1)).card := Finset.card_le_card hN_sub
      _ = 3 ^ (d - 1) := card_sliceFinset i (-1)
  have hsum : (∑ v ∈ S, v) i = (P.card : ℤ) - (N.card : ℤ) := by
    rw [Finset.sum_apply]
    have hsplit : ∀ v ∈ S, v i = (if v i = 1 then (1 : ℤ) else 0) -
        (if v i = -1 then (1 : ℤ) else 0) := by
      intro v hv
      have h := hS_mem v hv i
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with h | h | h <;> simp [h]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib]
    simp [P, N, Finset.sum_boole]
  rw [hsum]
  rw [abs_le]
  constructor <;> omega

private lemma claim5 {d : ℕ} (hd : 2 ≤ d) :
    ∃ z ∈ subsetSums d, ∃ i : Fin d, z i = ((3 ^ (d - 1) : ℕ) : ℤ) := by
  let i0 : Fin d := ⟨0, by omega⟩
  let S : Finset (Fin d → ℤ) := sliceFinset i0 1
  refine ⟨∑ v ∈ S, v, ⟨S, ?_, rfl⟩, i0, ?_⟩
  · intro v hv j
    rcases Finset.mem_image.mp hv with ⟨f, _, rfl⟩
    simp only [sliceEmbed]
    split_ifs
    · simp
    · exact fin3ToInt_mem _
  · rw [Finset.sum_apply]
    have hval : ∀ v ∈ S, v i0 = 1 := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨f, _, rfl⟩
      simp [sliceEmbed]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, card_sliceFinset i0 1]
    simp

end OMA.P_mo_360487

theorem OMA.solution : type_of% @OMA.S_mo_360487.main := fun _d hd =>
  ⟨OMA.P_mo_360487.claim1 hd,
   OMA.P_mo_360487.claim2 hd,
   OMA.P_mo_360487.claim3 hd,
   OMA.P_mo_360487.claim4,
   OMA.P_mo_360487.claim5 hd⟩
