import OMAStatements.S_mo_461264
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_461264.main := by
  intro n k hk hn
  have hpos : 0 < k := by omega
  letI : NeZero k := ⟨by omega⟩
  constructor
  · intro H
    by_contra! h
    let p : Fin n → Fin k := fun i => ⟨i.val % k, Nat.mod_lt _ hpos⟩
    let d : Fin n → Fin k := fun i => ⟨i.val / k, (Nat.div_lt_iff_lt_mul hpos).2 (lt_of_lt_of_le i.isLt h)⟩
    let q : Fin n → Fin k := fun i => p i + d i
    let e : Fin k → Fin n := fun j => ⟨j.val, lt_trans j.isLt hn⟩
    have pe (j : Fin k) : p (e j) = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
    have de (j : Fin k) : d (e j) = 0 := Fin.ext (Nat.div_eq_of_lt j.isLt)
    have qe (j : Fin k) : q (e j) = j := by simp [q, pe, de]
    let a : Fin n := ⟨k, hn⟩
    have pa : p a = 0 := Fin.ext (Nat.mod_self k)
    have da : d a ≠ 0 := by
      intro he
      have hh := congrArg Fin.val he
      change k / k = 0 at hh
      simp [Nat.div_self hpos] at hh
    have diff : ¬ ∀ x y, p x = p y ↔ q x = q y := by
      intro same
      have he := (same a (e 0)).mp (pa.trans (pe 0).symm)
      simp [qe, q, pa, pe, de] at he
      exact da he
    obtain ⟨x,y,hxy,hp,hq⟩ := H p q (fun j => ⟨_, pe j⟩) (fun j => ⟨_, qe j⟩) diff
    change p x + d x = p y + d y at hq
    rw [hp] at hq
    have hd := congrArg Fin.val (add_left_cancel hq)
    have hm := congrArg Fin.val hp
    change x.val / k = y.val / k at hd
    change x.val % k = y.val % k at hm
    apply hxy
    apply Fin.ext
    calc
      _ = x.val % k + k * (x.val / k) := (Nat.mod_add_div _ _).symm
      _ = y.val % k + k * (y.val / k) := by rw [hd, hm]
      _ = _ := Nat.mod_add_div _ _
  · intro h p q _ _ _
    by_contra! bad
    have inj : Function.Injective (fun x => (p x, q x)) := by
      intro x y he
      by_contra hnxy
      exact bad x y hnxy (congrArg Prod.fst he) (congrArg Prod.snd he)
    have hc := Fintype.card_le_of_injective _ inj
    simp at hc
    omega
