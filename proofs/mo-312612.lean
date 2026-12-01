import OMAStatements.S_mo_312612

namespace OMA.X_mo_312612

def pat : Fin 3 → ZMod 3 × ZMod 3 := ![(0, 0), (2, 1), (1, 2)]

lemma pat_cov : ∀ a b : ZMod 3, ∃ k : Fin 3,
    (a - (pat k).1 = 0 ∨ a - (pat k).1 = 1) ∧ (b - (pat k).2 = 0 ∨ b - (pat k).2 = 1) := by
  decide

lemma last_cov : ∀ a : ZMod 3, ∃ s : Bool,
    a - (if s then 2 else 0) = 0 ∨ a - (if s then 2 else 0) = 1 := by
  decide

def build (n : ℕ) (cs : (Fin (n / 2) → Fin 3) × Bool) : Fin n → ZMod 3 := fun i =>
  if h : (i : ℕ) / 2 < n / 2 then
    (if (i : ℕ) % 2 = 0 then (pat (cs.1 ⟨(i : ℕ) / 2, h⟩)).1 else (pat (cs.1 ⟨(i : ℕ) / 2, h⟩)).2)
  else (if cs.2 then 2 else 0)

def dom (n : ℕ) : Finset ((Fin (n / 2) → Fin 3) × Bool) :=
  Finset.univ ×ˢ (if n % 2 = 0 then {false} else Finset.univ)

def T (n : ℕ) : Finset (Fin n → ZMod 3) := (dom n).image (build n)

lemma card_T (n : ℕ) : (T n).card ≤ 3 ^ (n / 2) * (n % 2 + 1) := by
  refine (Finset.card_image_le).trans (le_of_eq ?_)
  unfold dom
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]
  congr 1
  split_ifs with h
  · simp [h]
  · have : n % 2 = 1 := by omega
    simp [this]

lemma covers (n : ℕ) : OMA.S_mo_312612.Covers n (T n) := by
  intro x
  have hp : ∀ j : Fin (n / 2), 2 * (j : ℕ) + 1 < n := by
    intro j; have := j.isLt; omega
  choose c hc using fun j : Fin (n / 2) =>
    pat_cov (x ⟨2 * (j : ℕ), by have := hp j; omega⟩) (x ⟨2 * (j : ℕ) + 1, hp j⟩)
  by_cases hn : n % 2 = 0
  · refine ⟨build n (c, false), Finset.mem_image_of_mem _ ?_, ?_⟩
    · simp [dom, hn]
    · intro i
      have hi : (i : ℕ) / 2 < n / 2 := by have := i.isLt; omega
      simp only [build, dif_pos hi]
      have := hc ⟨(i : ℕ) / 2, hi⟩
      split_ifs with h2
      · have e : x i = x ⟨2 * ((i : ℕ) / 2), by have := hp ⟨_, hi⟩; omega⟩ :=
          congrArg x (Fin.ext (by simp; omega))
        rw [e]; exact this.1
      · have e : x i = x ⟨2 * ((i : ℕ) / 2) + 1, hp ⟨_, hi⟩⟩ :=
          congrArg x (Fin.ext (by simp; omega))
        rw [e]; exact this.2
  · have hn1 : 0 < n := by omega
    obtain ⟨s, hs⟩ := last_cov (x ⟨n - 1, by omega⟩)
    refine ⟨build n (c, s), Finset.mem_image_of_mem _ ?_, ?_⟩
    · simp [dom, hn]
    · intro i
      by_cases hi : (i : ℕ) / 2 < n / 2
      · simp only [build, dif_pos hi]
        have := hc ⟨(i : ℕ) / 2, hi⟩
        split_ifs with h2
        · have e : x i = x ⟨2 * ((i : ℕ) / 2), by have := hp ⟨_, hi⟩; omega⟩ :=
            congrArg x (Fin.ext (by simp; omega))
          rw [e]; exact this.1
        · have e : x i = x ⟨2 * ((i : ℕ) / 2) + 1, hp ⟨_, hi⟩⟩ :=
            congrArg x (Fin.ext (by simp; omega))
          rw [e]; exact this.2
      · simp only [build, dif_neg hi]
        have e : x i = x ⟨n - 1, by omega⟩ := congrArg x (Fin.ext (by have := i.isLt; simp; omega))
        rw [e]; exact hs

end OMA.X_mo_312612

open OMA.X_mo_312612 in
theorem OMA.solution : type_of% @OMA.S_mo_312612.main := by
  intro n hn
  refine ⟨T n, covers n, ?_⟩
  have hc := card_T n
  have hc' : ((T n).card : ℝ) ≤ ((3 ^ (n / 2) * (n % 2 + 1) : ℕ) : ℝ) := by exact_mod_cast hc
  refine hc'.trans ?_
  rw [Finset.mem_Icc] at hn
  obtain ⟨h1, h2⟩ := hn
  interval_cases n <;> norm_num
