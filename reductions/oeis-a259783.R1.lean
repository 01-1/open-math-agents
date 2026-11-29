import OMAStatements.S_oeis_a259783

-- Credit: @manolosake

namespace BandwidthRestart

/-- A scalar recurrence with nonzero constant coefficient propagates a zero tail backwards. -/
theorem zero_tail {d : ℕ} (hd : 0 < d) {c : Fin d → ℚ} (hc : c ⟨0,hd⟩ ≠ 0)
    (e : ℕ → ℚ) (law : ∀ n, e (n+d)=∑ i : Fin d, c i*e (n+i.val))
    (N : ℕ) (hN : ∀ n, N≤n → e n=0) : ∀ n, e n=0 := by
  have back (n : ℕ) (vanishes : ∀ m, n < m → e m=0) : e n=0 := by
    let z : Fin d := ⟨0,hd⟩
    have only : (∑ i : Fin d,c i*e (n+i.val))=c z*e n := by
      rw [Finset.sum_eq_single z]
      · rfl
      · intro i _ hi
        have h : 0 < i.val := by
          by_contra! hi'
          exact hi (Fin.ext (by change i.val=0; omega))
        simp [vanishes (n+i.val) (by omega)]
      · simp
    have he := law n
    rw [vanishes _ (by omega),only] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hc
  have drain (k : ℕ) : ∀ n, N≤n+k → e n=0 := by
    induction k with
    | zero => simpa using hN
    | succ k ih => intro n hn; exact back n (fun m h => ih m (by omega))
  intro n
  exact drain N n (by omega)

/-- Any eventual linear relation restarts at zero for a sequence obeying a reversible recurrence. -/
theorem restart {d : ℕ} (hd : 0 < d) (s : ℕ → ℚ) (c : Fin d → ℚ) (hc : c ⟨0,hd⟩ ≠ 0)
    (law : ∀ n, s (n+d)=∑ i : Fin d, c i*s (n+i.val)) (r N : ℕ) (t : Fin r → ℚ)
    (h : ∀ n, N≤n → s (n+r)=∑ j : Fin r, t j*s (n+j.val)) :
    ∀ n, s (n+r)=∑ j : Fin r, t j*s (n+j.val) := by
  let e := fun n => s (n+r)-∑ j : Fin r,t j*s (n+j.val)
  have residual_law (n : ℕ) : e (n+d)=∑ i : Fin d,c i*e (n+i.val) := by
    have shift (j : ℕ) : s (n+d+j)=∑ i : Fin d,c i*s (n+i.val+j) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using law (n+j)
    change s (n+d+r) - ∑ j : Fin r,t j*s (n+d+j.val)=_
    simp_rw [shift]
    simp only [e,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  intro n
  exact sub_eq_zero.mp (zero_tail hd hc e residual_law N (fun n hn => sub_eq_zero.mpr (h n hn)) n)

end BandwidthRestart

namespace BandwidthRestart

/-- An obstruction on the shifted initial window makes the maximal recurrence reversible. -/
theorem reversible {D : ℕ} (s : ℕ → ℚ) (c : Fin (D+1) → ℚ)
    (law : ∀ n, s (n+(D+1))=∑ i : Fin (D+1),c i*s (n+i.val))
    (block : ∀ t : Fin D → ℚ, ∃ n < D+1, s (n+1+D) ≠ ∑ j : Fin D,t j*s (n+1+j.val)) :
    c 0 ≠ 0 := by
  intro hzero
  obtain ⟨n,_,bad⟩ := block (fun j => c j.succ)
  have h := law n
  rw [Fin.sum_univ_succ] at h
  simp only [hzero,zero_mul,zero_add,Fin.val_succ] at h
  apply bad
  simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

theorem minimal {D : ℕ} (s : ℕ → ℚ) (c : Fin (D+1) → ℚ)
    (law : ∀ n, s (n+(D+1))=∑ i : Fin (D+1),c i*s (n+i.val))
    (block : ∀ r, r < D+1 → ∀ t : Fin r → ℚ, ∃ n < D+1,
      s (n+1+r) ≠ ∑ j : Fin r,t j*s (n+1+j.val))
    (r N : ℕ) (t : Fin r → ℚ) (eventual : ∀ n, N≤n → s (n+r)=∑ j : Fin r,t j*s (n+j.val)) :
    D+1 ≤ r := by
  by_contra! short
  have hc := reversible s c law (block D (by omega))
  obtain ⟨n,_,bad⟩ := block r short t
  exact bad (restart (Nat.zero_lt_succ D) s c hc law r N t eventual (n+1))

end BandwidthRestart

namespace OMA.R_oeis_a259783_R1
open OMA.S_oeis_a259783

/-- The transpose-symmetric transfer gives a monic upper recurrence from the empty permutation onward. -/
def H1 : Prop := HasRecurrence 92890 0

/-- A finite shifted Hankel window excludes every smaller linear recurrence in the actual counts. -/
def H2 : Prop := ∀ r : ℕ, r < 92890 → ∀ t : Fin r → ℚ, ∃ n < 92890,
  (sequence (n+1+r) : ℚ) ≠ ∑ j : Fin r,t j*sequence (n+1+j.val)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a259783.main := by
  intro upper obstruction
  refine ⟨upper,?_⟩
  obtain ⟨c,law⟩ := upper
  rintro r N ⟨t,eventual⟩
  exact BandwidthRestart.minimal (D:=92889) (fun n => (sequence n : ℚ)) c
    (fun n => law n (Nat.zero_le n)) obstruction r N t eventual

end OMA.R_oeis_a259783_R1
