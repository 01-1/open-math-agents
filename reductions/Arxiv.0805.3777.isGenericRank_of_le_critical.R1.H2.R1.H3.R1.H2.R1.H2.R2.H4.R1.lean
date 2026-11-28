import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R2

/-!
Mix one-slice blocks and two-slice pencils on an odd axis. Only the
endpoints that pass neither test need new generic-rank arguments.
-/

open Arxiv.«0805.3777»

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R2_H4_R1

/-- Residual endpoints of first dimension four or five. -/
def H1 : Prop :=
  ∀ a b r : ℕ, 4 ≤ a → a ≤ 5 → a ≤ b → 0 < r → r+1 < (a-1)*(b-1) →
    let d := a+b-2
    let N := r*d/(a*b-r)
    b+2 ≤ N → (r-1)*d/(a*b-(r-1)) < N →
    let pencil (u v w : ℕ) := ∃ h m, w=2*h ∧ h*m ≤ r ∧ 2 ≤ m ∧
      m ≤ u ∧ m ≤ v ∧ m ≤ r ∧ 2*(u*v-r) ≤ m*(u+v-2)
    let mixed (u v w : ℕ) := ∃ h m s, w=2*h+1 ∧ h*m+s ≤ r ∧ 2 ≤ m ∧
      m ≤ u ∧ m ≤ v ∧ m ≤ r ∧ 2*(u*v-r) ≤ m*(u+v-2) ∧
      s ≤ u ∧ s ≤ v ∧ s ≤ r ∧ (u-s)*(v-s) ≤ r-s
    ¬(pencil a b N ∨ pencil b N a ∨ pencil a N b) →
    ¬(mixed a b N ∨ mixed b N a ∨ mixed a N b) →
    IsGenericRank [a,b,N] r

/-- Residual endpoints of first dimension at least six. -/
def H2 : Prop :=
  ∀ a b r : ℕ, 6 ≤ a → a ≤ b → 0 < r → r+1 < (a-1)*(b-1) →
    let d := a+b-2
    let N := r*d/(a*b-r)
    b+2 ≤ N → (r-1)*d/(a*b-(r-1)) < N →
    let pencil (u v w : ℕ) := ∃ h m, w=2*h ∧ h*m ≤ r ∧ 2 ≤ m ∧
      m ≤ u ∧ m ≤ v ∧ m ≤ r ∧ 2*(u*v-r) ≤ m*(u+v-2)
    let mixed (u v w : ℕ) := ∃ h m s, w=2*h+1 ∧ h*m+s ≤ r ∧ 2 ≤ m ∧
      m ≤ u ∧ m ≤ v ∧ m ≤ r ∧ 2*(u*v-r) ≤ m*(u+v-2) ∧
      s ≤ u ∧ s ≤ v ∧ s ≤ r ∧ (u-s)*(v-s) ≤ r-s
    ¬(pencil a b N ∨ pencil b N a ∨ pencil a N b) →
    ¬(mixed a b N ∨ mixed b N a ∨ mixed a N b) →
    IsGenericRank [a,b,N] r

section Proof

/-- The active points give their rows and columns, and the exterior
rank-one products cover the remaining rectangle. -/
theorem local_singleton {a b s r : ℕ} (ha : s ≤ a) (hb : s ≤ b) (hr : s ≤ r)
    (room : (a-s)*(b-s) ≤ r-s) :
    ∃ x : Fin s → Fin a → ℂ, ∃ y : Fin s → Fin b → ℂ, ∃ z : Fin s → Fin 1 → ℂ,
    ∃ x' : Fin (r-s) → Fin a → ℂ, ∃ y' : Fin (r-s) → Fin b → ℂ,
    ∀ T : Fin a → Fin b → Fin 1 → ℂ,
      ∃ u : Fin s → Fin a → ℂ, ∃ v : Fin s → Fin b → ℂ,
      ∃ w : Fin s → Fin 1 → ℂ, ∃ w' : Fin (r-s) → Fin 1 → ℂ, ∀ i j k,
        T i j k = (∑ t, (u t i*(y t j*z t k)+x t i*(v t j*z t k)+x t i*(y t j*w t k))) +
          ∑ t, x' t i*(y' t j*w' t k) := by
  classical
  let x (t : Fin s) (i : Fin a) : ℂ := if Fin.castLE ha t = i then 1 else 0
  let y (t : Fin s) (j : Fin b) : ℂ := if Fin.castLE hb t = j then 1 else 0
  let z (_ : Fin s) (_ : Fin 1) : ℂ := 1
  let Q := (Fin (a-s) × Fin (b-s)) ⊕ Fin (r-s-(a-s)*(b-s))
  let e : Q ≃ Fin (r-s) := Fintype.equivFinOfCardEq (by
    simp only [Q, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega)
  let row (i : Fin (a-s)) : Fin a := ⟨s+i.val, by omega⟩
  let col (j : Fin (b-s)) : Fin b := ⟨s+j.val, by omega⟩
  let x' (t : Fin (r-s)) (i : Fin a) : ℂ :=
    (e.symm t).elim (fun p => if row p.1 = i then 1 else 0) (fun _ => 0)
  let y' (t : Fin (r-s)) (j : Fin b) : ℂ :=
    (e.symm t).elim (fun p => if col p.2 = j then 1 else 0) (fun _ => 0)
  refine ⟨x, y, z, x', y', HigherPencil.augmented_span_of_annihilator _ _ _ _ _ ?_⟩
  intro H rows cols _ ext
  funext i j k
  by_cases hi : i.val < s
  · have e₁ : Fin.castLE ha (⟨i.val, hi⟩ : Fin s) = i := Fin.ext rfl
    have hc := cols ⟨i.val, hi⟩ j
    simp only [x, z, e₁, mul_one, Fin.sum_univ_one, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true] at hc
    simpa only [Pi.zero_apply, Subsingleton.elim (0 : Fin 1) k] using hc
  by_cases hj : j.val < s
  · have e₂ : Fin.castLE hb (⟨j.val, hj⟩ : Fin s) = j := Fin.ext rfl
    have hc := rows ⟨j.val, hj⟩ i
    simp only [y, z, e₂, mul_one, Fin.sum_univ_one, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true] at hc
    simpa only [Pi.zero_apply, Subsingleton.elim (0 : Fin 1) k] using hc
  let i₀ : Fin (a-s) := ⟨i.val-s, by omega⟩
  let j₀ : Fin (b-s) := ⟨j.val-s, by omega⟩
  have e₁ : row i₀ = i := Fin.ext (by dsimp [row, i₀]; omega)
  have e₂ : col j₀ = j := Fin.ext (by dsimp [col, j₀]; omega)
  simpa [x', y', e₁, e₂, ite_mul, Finset.sum_ite_eq'] using ext (e (.inl (i₀,j₀))) k

/-- Assemble any number of pencils and one singleton along the third axis. -/
theorem mixed_third (a b h m s r : ℕ) (slots : h*m+s ≤ r)
    (hm : 2 ≤ m) (hma : m ≤ a) (hmb : m ≤ b) (hmr : m ≤ r)
    (hp : 2*(a*b-r) ≤ m*(a+b-2)) (hsa : s ≤ a) (hsb : s ≤ b) (hsr : s ≤ r)
    (hs : (a-s)*(b-s) ≤ r-s) :
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin (2*h+1) → ℂ,
    ∀ T : Fin a → Fin b → Fin (2*h+1) → ℂ,
      ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin (2*h+1) → ℂ,
      ∀ i j k, T i j k = ∑ t, (u t i*(y t j*z t k)+x t i*(v t j*z t k)+x t i*(y t j*w t k)) := by
  let width (q : Fin (h+1)) : ℕ := if q.val<h then 2 else 1
  let mark (q : Fin (h+1)) : ℕ := if q.val<h then m else s
  have hwidth : (∑ q, width q) = 2*h+1 := by
    rw [Fin.sum_univ_castSucc]
    simp [width, Nat.mul_comm]
  have hmark : (∑ q, mark q) = h*m+s := by
    rw [Fin.sum_univ_castSucc]
    simp [mark]
  have cover := CriticalHigher.Blocks.different_block_tangent a b (h+1) r width mark
    (hmark.symm ▸ slots)
  rw [hwidth] at cover
  let localProblem (w l : ℕ) : Prop :=
    ∃ x : Fin l → Fin a → ℂ, ∃ y : Fin l → Fin b → ℂ, ∃ z : Fin l → Fin w → ℂ,
      ∃ x' : Fin (r-l) → Fin a → ℂ, ∃ y' : Fin (r-l) → Fin b → ℂ,
      ∀ T : Fin a → Fin b → Fin w → ℂ,
        ∃ u : Fin l → Fin a → ℂ, ∃ v : Fin l → Fin b → ℂ,
        ∃ s : Fin l → Fin w → ℂ, ∃ s' : Fin (r-l) → Fin w → ℂ, ∀ i j k,
          T i j k=(∑ t,(u t i*(y t j*z t k)+x t i*(v t j*z t k)+x t i*(y t j*s t k))) +
            ∑ t,x' t i*(y' t j*s' t k)
  have need : ∀ q, localProblem (width q) (mark q) := by
    intro q
    by_cases hq : q.val<h
    · rw [show width q = 2 from if_pos hq, show mark q = m from if_pos hq]
      exact HigherPencil.local_pencil_fin hm hma hmb hmr hp
    · rw [show width q = 1 from if_neg hq, show mark q = s from if_neg hq]
      exact local_singleton hsa hsb hsr hs
  exact cover need

/-- One may use the mixed blocks on any of the three axes. -/
theorem mixed_screen {a b n r : ℕ}
    (screen :
      let mixed (u v w : ℕ) := ∃ h m s, w=2*h+1 ∧ h*m+s ≤ r ∧ 2 ≤ m ∧
        m ≤ u ∧ m ≤ v ∧ m ≤ r ∧ 2*(u*v-r) ≤ m*(u+v-2) ∧
        s ≤ u ∧ s ≤ v ∧ s ≤ r ∧ (u-s)*(v-s) ≤ r-s
      mixed a b n ∨ mixed b n a ∨ mixed a n b) :
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin n → ℂ,
    ∀ T : Fin a → Fin b → Fin n → ℂ,
      ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin n → ℂ,
      ∀ i j k, T i j k = ∑ t, (u t i*(y t j*z t k)+x t i*(v t j*z t k)+x t i*(y t j*w t k)) := by
  rcases screen with ⟨h,m,s,rfl,hslot,hm,hma,hmb,hmr,hp,hsa,hsb,hsr,hs⟩ |
    ⟨h,m,s,rfl,hslot,hm,hma,hmb,hmr,hp,hsa,hsb,hsr,hs⟩ |
    ⟨h,m,s,rfl,hslot,hm,hma,hmb,hmr,hp,hsa,hsb,hsr,hs⟩
  · exact mixed_third a b h m s r hslot hm hma hmb hmr hp hsa hsb hsr hs
  · exact CriticalHigher.Blocks.tangent_cycle
      (mixed_third b n h m s r hslot hm hma hmb hmr hp hsa hsb hsr hs)
  · exact CriticalHigher.Blocks.tangent_swap_last
      (mixed_third a n h m s r hslot hm hma hmb hmr hp hsa hsb hsr hs)

/-- A format missed by all the uniform pencil tests. -/
theorem rank_4_8_11 : IsGenericRank [4,8,11] 17 := by
  exact CriticalLastSlice.TwoPlanes.generic_rank_of_witness (by decide) (by decide)
    (by decide) (by decide)
    (mixed_third 4 8 5 3 2 17 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

theorem criterion_equiv : (H1 ∧ H2) ↔
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R2.H4 := by
  constructor
  · rintro ⟨small,large⟩ a b r ha hab hr level A d N start present pencil unscreened D
    let mixed (u v w : ℕ) := ∃ h m s, w=2*h+1 ∧ h*m+s ≤ r ∧ 2 ≤ m ∧
      m ≤ u ∧ m ≤ v ∧ m ≤ r ∧ 2*(u*v-r) ≤ m*(u+v-2) ∧
      s ≤ u ∧ s ≤ v ∧ s ≤ r ∧ (u-s)*(v-s) ≤ r-s
    by_cases h : mixed a b N ∨ mixed b N a ∨ mixed a N b
    · exact CriticalReduction.bounded_of_witness (mixed_screen h)
    · have rank : IsGenericRank [a,b,N] r := by
        by_cases asmall : a ≤ 5
        · exact small a b r ha asmall hab hr level start present unscreened h
        · exact large a b r (by omega) hab hr level start present unscreened h
      exact CriticalReduction.bounded_of_witness (CriticalHigher.GenericTangent.of_generic rank)
  · intro h
    have rank (a b r : ℕ) (ha : 4 ≤ a) (hab : a ≤ b) (hr : 0<r)
        (level : r+1 < (a-1)*(b-1)) :
        let d := a+b-2
        let N := r*d/(a*b-r)
        b+2 ≤ N → (r-1)*d/(a*b-(r-1)) < N →
        let pencil (u v w : ℕ) := ∃ h m, w=2*h ∧ h*m ≤ r ∧ 2 ≤ m ∧
          m ≤ u ∧ m ≤ v ∧ m ≤ r ∧ 2*(u*v-r) ≤ m*(u+v-2)
        ¬(pencil a b N ∨ pencil b N a ∨ pencil a N b) → IsGenericRank [a,b,N] r := by
      intro d N hstart present pencil hno
      have hproper := (CriticalHigher.available_normals (by omega : 3 ≤ a) hab level).1
      have hcount := (CriticalHigher.count_interval (by dsimp [d]; omega : 0<d) hr hproper).mpr
        ⟨present, show N ≤ r*d/(a*b-r) from le_rfl⟩
      have count : r = a*b*N ⌈/⌉ (a+b+N-2) := by
        have hd : d+N = a+b+N-2 := by dsimp [d]; omega
        rw [hd] at hcount
        exact hcount.symm
      obtain ⟨x,y,z,witness⟩ := h a b r ha hab hr level hstart present hno
      exact CriticalLastSlice.TwoPlanes.generic_rank_of_witness (by omega) hab (by omega) count
        ⟨fun t i => (x t i).val, fun t j => (y t j).val, fun t k => (z t k).val, witness⟩
    constructor
    · intro a b r ha _ hab hr level d N hstart present pencil mixed hp _
      exact rank a b r ha hab hr level hstart present hp
    · intro a b r ha hab hr level d N hstart present pencil mixed hp _
      exact rank a b r (by omega) hab hr level hstart present hp

theorem main : H1 → H2 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R2.H4 :=
  fun h1 h2 => criterion_equiv.mp ⟨h1,h2⟩

end Proof

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R2_H4_R1
