import OMAStatements.S_mo_218623
import Mathlib
open OMA.S_mo_218623
private def val (t : Table) (f : ℕ → ℚ) := (t.map (fun p => (p.2 : ℚ) * f p.1)).sum
private theorem interchange (t : Table) (s : Finset ℕ) (g : ℕ → ℕ × ℤ → ℚ) :
    (∑ k ∈ s, (t.map (g k)).sum) = (t.map (fun p => ∑ k ∈ s, g k p)).sum := by
  induction t with
  | nil => simp
  | cons p t ih => simp [Finset.sum_add_distrib, ih]
private theorem rowcast (a k : ℕ) (t : Table) (f : ℕ → ℚ) :
    (((t.map (fun p => (if p.1 = k then p.2 else 0) - (if Nat.lcm a p.1 = k then p.2 else 0))).sum : ℤ) : ℚ) * f k =
    (t.map (fun p => (if p.1 = k then (p.2 : ℚ) * f k else 0) - (if Nat.lcm a p.1 = k then (p.2 : ℚ) * f k else 0))).sum := by
  induction t with
  | nil => simp
  | cons p t ih => simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul, ih]; split_ifs <;> simp
private theorem update_val (a : ℕ) (t : Table) (f : ℕ → ℚ) :
    val (update a t) f = val t (fun n => f n - f (Nat.lcm a n)) := by
  unfold val update
  simp only [List.map_map, Function.comp_def, rowcast]
  rw [← List.sum_toFinset _ ((pushKeys a t).sort_nodup _), Finset.sort_toFinset, interchange]
  congr 1
  apply List.map_congr_left
  intro p hp
  have h1 : p.1 ∈ pushKeys a t := Finset.mem_union_left _ (by simpa using List.mem_map_of_mem (f := Prod.fst) hp)
  have h2 : Nat.lcm a p.1 ∈ pushKeys a t := Finset.mem_union_right _ (by simpa using List.mem_map_of_mem (f := fun q : ℕ × ℤ => Nat.lcm a q.1) hp)
  simp [Finset.sum_sub_distrib, h1, h2, mul_sub]
private theorem all_val (as : List ℕ) (hd : as.Nodup) (f : ℕ → ℚ) :
    val (rows as) f = ∑ s ∈ as.toFinset.powerset, (-1 : ℚ)^s.card * f (s.lcm (fun n : ℕ => n)) := by
  induction as generalizing f with
  | nil => simp [val, rows]
  | cons a as ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hd
    have hn : ∀ s ∈ as.toFinset.powerset, a ∉ s := fun s hs h => ha (List.mem_toFinset.mp (Finset.mem_powerset.mp hs h))
    rw [rows, update_val, ih ht, List.toFinset_cons, Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
    · simp only [mul_sub, Finset.sum_sub_distrib, Finset.lcm_insert]
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro s hs
      simp [Finset.card_insert_of_notMem (hn s hs), pow_succ]; rfl
    · intro s hs u hu eq
      simpa [Finset.erase_insert (hn s hs), Finset.erase_insert (hn u hu)] using congrArg (fun v : Finset ℕ => v.erase a) eq
    · rw [Finset.disjoint_left]
      intro s hs h
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
      exact hn _ hs (Finset.mem_insert_self _ _)
theorem OMA.solution : type_of% @OMA.S_mo_218623.main := by
  intro as hd _
  exact congrArg (fun q : ℚ => 1 - q) (all_val as hd (fun n : ℕ => (n : ℚ)⁻¹))
