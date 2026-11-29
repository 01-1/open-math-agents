import OMAStatements.S_mo_481671

/-! A six-ballot certificate, independent of the earlier proofs by Sai-yr
and max-otc and the four-ballot construction by KoaOkano. Unanimous comparisons
encode directed triangle edges. Each majority comparison must be assigned to
one covering order, but every assignment makes a triangle monochromatic. -/
open OMA.S_mo_481671

private def perm (p q : List (Fin 14))
    (hp : ∀ i : Fin 14, q.getD ((p.getD i 0).val) 0 = i)
    (hq : ∀ i : Fin 14, p.getD ((q.getD i 0).val) 0 = i) : Equiv.Perm (Fin 14) :=
  ⟨fun i => p.getD i 0, fun i => q.getD i 0, hp, hq⟩

private def ballots : List (Equiv.Perm (Fin 14)) := [
  perm [8, 9, 10, 0, 6, 7, 4, 5, 11, 1, 12, 2, 13, 3] [3, 9, 11, 13, 6, 7, 4, 5, 0, 1, 2, 8, 10, 12] (by decide) (by decide),
  perm [10, 0, 6, 7, 8, 9, 4, 5, 11, 1, 12, 2, 13, 3] [1, 9, 11, 13, 6, 7, 2, 3, 4, 5, 0, 8, 10, 12] (by decide) (by decide),
  perm [10, 0, 11, 1, 4, 5, 12, 2, 6, 7, 8, 9, 13, 3] [1, 3, 7, 13, 4, 5, 8, 9, 10, 11, 0, 2, 6, 12] (by decide) (by decide),
  perm [3, 4, 5, 6, 12, 0, 13, 1, 7, 8, 9, 2, 10, 11] [5, 7, 11, 0, 1, 2, 3, 8, 9, 10, 12, 13, 4, 6] (by decide) (by decide),
  perm [5, 6, 7, 8, 12, 0, 13, 1, 9, 2, 3, 4, 10, 11] [5, 7, 9, 10, 11, 0, 1, 2, 3, 8, 12, 13, 4, 6] (by decide) (by decide),
  perm [11, 0, 12, 1, 13, 2, 9, 10, 3, 4, 5, 6, 7, 8] [1, 3, 5, 8, 9, 10, 11, 12, 13, 6, 7, 0, 2, 4] (by decide) (by decide)]

private def a (i : Fin 7) : Fin 14 := ⟨2*i.val, by omega⟩
private def b (i : Fin 7) : Fin 14 := ⟨2*i.val+1, by omega⟩

private def tri (t : Fin 12) : Fin 7 × Fin 7 × Fin 7 :=
  [(0,1,2),(0,4,3),(1,4,3),(2,4,3),(1,2,5),(2,5,3),
   (0,4,5),(1,4,5),(0,6,2),(0,6,3),(1,6,3),(2,4,6)].getD t (0,0,0)

private theorem mono : ∀ c : Fin 7 → Bool, ∃ t : Fin 12,
    c (tri t).1 = c (tri t).2.1 ∧ c (tri t).1 = c (tri t).2.2 := by
  decide +kernel

private theorem votes : ∀ t : Fin 12,
    2 ≤ _root_.OMA.S_mo_481671.multiplicity ballots (b (tri t).1) (a (tri t).2.1) ∧
    2 ≤ _root_.OMA.S_mo_481671.multiplicity ballots (b (tri t).2.1) (a (tri t).2.2) ∧
    2 ≤ _root_.OMA.S_mo_481671.multiplicity ballots (b (tri t).2.2) (a (tri t).1) := by decide

private theorem pairVotes : ∀ i : Fin 7, 1 ≤ _root_.OMA.S_mo_481671.multiplicity ballots (a i) (b i) := by decide

private theorem both {p q : Equiv.Perm (Fin 14)} {x y : Fin 14}
    (h : 2 ≤ _root_.OMA.S_mo_481671.multiplicity [p,q] x y) : p x < p y ∧ q x < q y := by
  by_cases e : x = y
  · simp [_root_.OMA.S_mo_481671.multiplicity,e] at h
  by_cases hp : p x < p y <;> by_cases hq : q x < q y <;>
    simp [_root_.OMA.S_mo_481671.multiplicity, e, hp, hq] at h ⊢

private theorem one {p q : Equiv.Perm (Fin 14)} {x y : Fin 14}
    (h : 1 ≤ _root_.OMA.S_mo_481671.multiplicity [p,q] x y) : p x < p y ∨ q x < q y := by
  by_cases e : x = y
  · simp [_root_.OMA.S_mo_481671.multiplicity,e] at h
  by_cases hp : p x < p y <;> by_cases hq : q x < q y <;>
    simp [_root_.OMA.S_mo_481671.multiplicity, e, hp, hq] at h ⊢

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_481671.main) := by
  intro h
  obtain ⟨p,q,cover⟩ := h 14 (by decide) ballots (by decide)
  have maj i := one (Nat.le_trans (pairVotes i) (cover (a i) (b i)))
  have edge {i j : Fin 7} (e : 2 ≤ _root_.OMA.S_mo_481671.multiplicity ballots (b i) (a j)) :=
    both (Nat.le_trans e (cover (b i) (a j)))
  let c (i : Fin 7) : Bool := decide (p (a i) < p (b i))
  obtain ⟨t, e₁, e₂⟩ := mono c
  let i := (tri t).1
  let j := (tri t).2.1
  let k := (tri t).2.2
  change c i = c j at e₁
  change c i = c k at e₂
  have cycle (r : Equiv.Perm (Fin 14))
      (hi : r (a i) < r (b i)) (hj : r (a j) < r (b j)) (hk : r (a k) < r (b k))
      (hij : r (b i) < r (a j)) (hjk : r (b j) < r (a k)) (hki : r (b k) < r (a i)) : False :=
    Fin.lt_irrefl _ (Fin.lt_trans hi (Fin.lt_trans hij (Fin.lt_trans hj (Fin.lt_trans hjk
      (Fin.lt_trans hk hki)))))
  have hij := edge (votes t).1
  have hjk := edge (votes t).2.1
  have hki := edge (votes t).2.2
  cases hc : c i with
  | false =>
    have miss (l : Fin 7) (eq : c i = c l) : q (a l) < q (b l) := by
      apply (maj l).resolve_left
      have hl : c l = false := eq.symm.trans hc
      simpa [c] using hl
    exact cycle q (miss i rfl) (miss j e₁) (miss k e₂) hij.2 hjk.2 hki.2
  | true =>
    have hit (l : Fin 7) (eq : c i = c l) : p (a l) < p (b l) := by
      have hl : c l = true := eq.symm.trans hc
      simpa [c] using hl
    exact cycle p (hit i rfl) (hit j e₁) (hit k e₂) hij.1 hjk.1 hki.1
