import OMAStatements.S_mo_479729
import Mathlib

/-! Sun's inequality for partitions into exactly k parts. The binomial estimates
below prove strict log-concavity when n exceeds (k+1)^4. Removing a column
handles the upper range via ordinary partition log-concavity. -/
/- Removing a column of height k converts partitions of m+k with k parts
to partitions of m with at most k parts. -/
namespace PartitionBoundary
open Multiset Nat.Partition OMA.S_mo_479729

private lemma increase_sum (s : Multiset ℕ) :
    (s.map Nat.succ).sum = s.sum+s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih => simp [ih]; omega

private lemma parts_bound (s : Multiset ℕ) (pos : ∀ x∈s, 0<x) : s.card ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hx := pos x (by simp)
    have hs := ih (fun y hy => pos y (by simp [hy]))
    simp; omega

private lemma restore (s : Multiset ℕ) (pos : ∀ x∈s, 0<x) :
    (((s.filter (1 < ·)).map Nat.pred).map Nat.succ) +
      replicate (s.card-(s.filter (1 < ·)).card) 1 = s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hx := pos x (by simp)
    have hs := ih (fun y hy => pos y (by simp [hy]))
    by_cases h : 1<x
    · simp only [filter_cons_of_pos _ h,map_cons,card_cons,Nat.add_sub_add_right,Multiset.cons_add,hs]
      rw [Nat.succ_pred_eq_of_pos hx]
    · obtain rfl : x=1 := by omega
      have le := Multiset.card_le_card (Multiset.filter_le (1 < ·) s)
      simp only [filter_cons_of_neg _ (lt_irrefl 1),card_cons]
      rw [show s.card+1-(s.filter (1 < ·)).card=(s.card-(s.filter (1 < ·)).card)+1 by omega,
        replicate_succ,Multiset.add_cons,hs]

private lemma strip_padded (s : Multiset ℕ) (pos : ∀ x∈s, 0<x) (r : ℕ) :
    (((s.map Nat.succ+replicate r 1).filter (1 < ·)).map Nat.pred)=s := by
  have h₁ : (s.map Nat.succ).filter (1 < ·) = s.map Nat.succ := by
    apply Multiset.filter_eq_self.mpr
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hx
    have := pos y hy
    omega
  have h₂ : (replicate r 1).filter (1 < ·)=0 := by
    exact Multiset.filter_eq_nil.mpr (fun x hx => by
      have := (Multiset.eq_of_mem_replicate hx); omega)
  simp [filter_add,h₁,h₂,map_map]

theorem plateau (m k : ℕ) (mk : m ≤ k) : p (m+k) k = Fintype.card (Nat.Partition m) := by
  classical
  let A := {q : Nat.Partition (m+k) | q.parts.card = k}
  let dec (q : A) : Multiset ℕ := (q.1.parts.filter (1 < ·)).map Nat.pred
  have restoreQ (q : A) : (dec q).map Nat.succ+replicate (k-(dec q).card) 1 = q.1.parts := by
    have h := restore q.1.parts (fun _ => q.1.parts_pos)
    simpa only [dec,card_map,show q.1.parts.card=k from q.2] using h
  have bound (q : A) : (dec q).card ≤ k := by
    simpa only [dec,card_map,←show q.1.parts.card=k from q.2] using Multiset.card_le_card (Multiset.filter_le (1 < ·) q.1.parts)
  let down (q : A) : Nat.Partition m :=
    ⟨dec q,by
       intro x hx
       obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hx
       have := (Multiset.mem_filter.mp hy).2
       change 0 < y-1
       omega,by
       have h := congrArg Multiset.sum (restoreQ q)
       simp only [sum_add,increase_sum,sum_replicate,nsmul_eq_mul,mul_one,Nat.cast_id,q.1.parts_sum] at h
       have := bound q
       omega⟩
  have pb (r : Nat.Partition m) : r.parts.card ≤ k :=
    (parts_bound _ (fun _ => r.parts_pos)).trans (r.parts_sum.le.trans mk)
  let up (r : Nat.Partition m) : A := ⟨⟨r.parts.map Nat.succ+replicate (k-r.parts.card) 1,by
    intro x hx
    rcases Multiset.mem_add.mp hx with hx|hx
    · obtain ⟨_,_,rfl⟩ := Multiset.mem_map.mp hx; omega
    · rw [Multiset.eq_of_mem_replicate hx]; decide, by
    simp only [sum_add,increase_sum,sum_replicate,nsmul_eq_mul,mul_one,Nat.cast_id,r.parts_sum]
    have := pb r; omega⟩,by
    change (r.parts.map Nat.succ+replicate (k-r.parts.card) 1).card=k
    simp only [card_add,card_map,card_replicate]
    have := pb r; omega⟩
  let e : A ≃ Nat.Partition m :=
    ⟨down,up,fun q => Subtype.ext (Nat.Partition.ext (restoreQ q)),fun r => Nat.Partition.ext
      (strip_padded _ (fun _ => r.parts_pos) _)⟩
  simpa [A,p,Fintype.card_subtype] using Fintype.card_congr e

end PartitionBoundary

/- Explicit uniform estimates for the first three columns of the partition table. -/
namespace PartitionFewParts
open Multiset OMA.S_mo_479729

lemma one (n : ℕ) : p n 1 ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨i,hi⟩ := Multiset.card_eq_one.mp (Finset.mem_filter.mp ha).2
  obtain ⟨j,hj⟩ := Multiset.card_eq_one.mp (Finset.mem_filter.mp hb).2
  have ei := a.parts_sum
  have ej := b.parts_sum
  rw [hi,sum_singleton] at ei
  rw [hj,sum_singleton] at ej
  exact Nat.Partition.ext (by rw [hi,hj,ei,ej])

lemma two (n : ℕ) : n/2 ≤ p n 2 := by
  classical
  let S := Finset.univ.filter (fun q : Nat.Partition n => q.parts.card=2)
  let mk (x : Fin (n/2)) : Nat.Partition n :=
    ⟨(x.val+1) ::ₘ {n-(x.val+1)},by
        intro y hy
        simp only [mem_cons,mem_singleton] at hy
        have := x.isLt
        omega,by simp only [sum_cons,sum_singleton]; have := x.isLt; omega⟩
  let f (x : Fin (n/2)) : ↥S := ⟨mk x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [mk]⟩⟩
  have inj : Function.Injective f := by
    intro x y eq
    have e := congrArg (fun q : ↥S => q.1.parts) eq
    have hx : x.val+1 ∈ (mk y).parts := by
      change (mk x).parts=(mk y).parts at e
      rw [←e]; simp [mk]
    simp only [mk,mem_cons,mem_singleton] at hx
    apply Fin.ext
    have := x.isLt
    have := y.isLt
    omega
  simpa [S,p,Fintype.card_subtype] using Fintype.card_le_of_injective f inj

lemma three (n : ℕ) : p n 3 ≤ (n/3)*(n/2) := by
  classical
  let S := Finset.univ.filter (fun q : Nat.Partition n => q.parts.card=3)
  have pick (q : ↥S) : ∃ a b c : ℕ, 0<a ∧ a≤b ∧ b≤c ∧ a+b+c=n ∧ q.1.parts={a,b,c} := by
    have len : (q.1.parts.sort (· ≤ ·)).length=3 :=
      (Multiset.length_sort ..).trans (Finset.mem_filter.mp q.2).2
    obtain ⟨a,b,c,ls⟩ := List.length_eq_three.mp len
    have ord := q.1.parts.pairwise_sort (· ≤ ·)
    rw [ls] at ord
    have ms := q.1.parts.sort_eq (· ≤ ·)
    rw [ls] at ms
    have sh : q.1.parts={a,b,c} := ms.symm
    have pos := q.1.parts_pos (i:=a) (by rw [sh]; simp)
    have sum := q.1.parts_sum
    rw [sh] at sum
    simp at sum ord
    exact ⟨a,b,c,pos,ord.1.1,ord.2,by omega,sh⟩
  choose a b c h using pick
  let f (q : ↥S) : Fin (n/3) × Fin (n/2) :=
    (⟨a q-1,by have := h q; omega⟩,⟨b q-1,by have := h q; omega⟩)
  have inj : Function.Injective f := by
    intro q r eq
    have hq := h q
    have hr := h r
    have ea := congrArg (fun t : Fin (n/3) × Fin (n/2) => t.1.val) eq
    have eb := congrArg (fun t : Fin (n/3) × Fin (n/2) => t.2.val) eq
    change a q-1=a r-1 at ea
    change b q-1=b r-1 at eb
    apply Subtype.ext
    apply Nat.Partition.ext
    rw [hq.2.2.2.2,hr.2.2.2.2,show a q=a r by omega,show b q=b r by omega,show c q=c r by omega]
  simpa [S,p,Fintype.card_subtype] using Fintype.card_le_of_injective f inj

theorem strict_two {n : ℕ} (hn : 6 ≤ n) : p n 1 * p n 3 < p n 2^2 := by
  calc
    p n 1 * p n 3 ≤ 1*((n/3)*(n/2)) := Nat.mul_le_mul (one n) (three n)
    _ < (n/2)*(n/2) := by rw [one_mul]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    _ ≤ p n 2^2 := by rw [pow_two]; exact Nat.mul_le_mul (two n) (two n)

end PartitionFewParts

/- Split a partition according to whether it contains a part of size one. -/
namespace PartitionRecurrence
open Multiset OMA.S_mo_479729
noncomputable section

lemma card_parts (n k : ℕ) : Fintype.card (({q : Nat.Partition n // q.parts.card=k}))=p n k := by
  classical
  simp [p,Fintype.card_subtype]

private lemma inc_sum (s : Multiset ℕ) : (s.map Nat.succ).sum = s.sum+s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih => simp [ih]; omega

private lemma map_back (s : Multiset ℕ) (h : ∀ x∈s, 0<x) :
    (s.map Nat.pred).map Nat.succ=s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [map_cons,Nat.succ_pred_eq_of_pos (h x (by simp)),
      ih (fun y hy => h y (by simp [hy]))]

private lemma withOne (n k : ℕ) :
    Nonempty ({q : ({q : Nat.Partition (n+1) // q.parts.card=(k+1)}) // 1∈q.1.parts} ≃ ({q : Nat.Partition n // q.parts.card=k})) := by
  refine ⟨{
      toFun q := by
        let t := q.1.1.parts.erase 1
        have he : 1 ::ₘ t=q.1.1.parts := Multiset.cons_erase q.2
        have hs := congrArg Multiset.sum he
        have hc := congrArg Multiset.card he
        simp only [sum_cons,q.1.1.parts_sum] at hs
        simp only [card_cons,q.1.2] at hc
        exact ⟨⟨t,fun hx => q.1.1.parts_pos (Multiset.erase_subset _ _ hx),by omega⟩,by change t.card=k; omega⟩
      invFun q := ⟨⟨⟨1 ::ₘ q.1.parts,by
        intro x hx
        rcases mem_cons.mp hx with rfl|hx
        · decide
        · exact q.1.parts_pos hx,by simp [q.1.parts_sum,Nat.add_comm]⟩,by simp [q.2]⟩,by simp⟩
      left_inv q := Subtype.ext (Subtype.ext (Nat.Partition.ext (Multiset.cons_erase q.2)))
      right_inv q := Subtype.ext (Nat.Partition.ext (Multiset.erase_cons_head ..))
  }⟩

private lemma withoutOne (n k : ℕ) (hk : k ≤ n) :
    Nonempty ({q : ({q : Nat.Partition (n+1) // q.parts.card=(k+1)}) // 1∉q.1.parts} ≃ ({q : Nat.Partition (n-k) // q.parts.card=(k+1)})) := by
  refine ⟨{
      toFun q := by
        let t := q.1.1.parts.map Nat.pred
        have back : t.map Nat.succ=q.1.1.parts := map_back _ (fun _ => q.1.1.parts_pos)
        have hs := congrArg Multiset.sum back
        have hc : t.card=k+1 := by simpa [t] using q.1.2
        rw [inc_sum,hc,q.1.1.parts_sum] at hs
        refine ⟨⟨t,?_,by omega⟩,hc⟩
        intro x hx
        obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
        have ip := q.1.1.parts_pos hi
        have ne : i≠1 := fun h => q.2 (h ▸ hi)
        change 0 < i-1
        omega
      invFun q := by
        let t := q.1.parts.map Nat.succ
        have hs : t.sum=n+1 := by rw [inc_sum,q.1.parts_sum,q.2]; omega
        refine ⟨⟨⟨t,?_,hs⟩,by simpa [t] using q.2⟩,?_⟩
        · intro x hx
          obtain ⟨_,_,rfl⟩ := mem_map.mp hx; omega
        · intro hx
          obtain ⟨i,hi,he⟩ := mem_map.mp hx
          have := q.1.parts_pos hi
          omega
      left_inv q := Subtype.ext (Subtype.ext (Nat.Partition.ext (map_back _ fun _ => q.1.1.parts_pos)))
      right_inv q := Subtype.ext (Nat.Partition.ext (by change ((q.1.parts.map Nat.succ).map Nat.pred)=_; simp [map_map]))
  }⟩

theorem split (n k : ℕ) (hk : k ≤ n) :
    p (n+1) (k+1)=p n k+p (n-k) (k+1) := by
  classical
  let e := ((Equiv.sumCompl (fun q : ({q : Nat.Partition (n+1) // q.parts.card=(k+1)}) => 1∈q.1.parts)).symm).trans
    (Equiv.sumCongr (Classical.choice (withOne n k)) (Classical.choice (withoutOne n k hk)))
  simpa only [Fintype.card_sum,card_parts] using Fintype.card_congr e

end
end PartitionRecurrence

/- Uniform binomial upper and lower estimates for partitions into exactly k parts. -/
namespace PartitionEstimates
open OMA.S_mo_479729 Nat

private lemma pascal_segment (b t k : ℕ) :
    b.choose (k+1) + t*b.choose k ≤ (b+t).choose (k+1) ∧
    (b+t).choose (k+1) ≤ b.choose (k+1)+t*(b+t-1).choose k := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [←Nat.add_assoc,Nat.choose_succ_succ',Nat.succ_mul,Nat.succ_mul]
    simp only [Nat.add_sub_cancel]
    have mono := Nat.choose_le_choose k (show b ≤ b+t by omega)
    have mono' := Nat.mul_le_mul_left t (Nat.choose_le_choose k (show b+t-1 ≤ b+t by omega))
    omega

private lemma one_eq (n : ℕ) : p (n+1) 1=1 := by
  have low : 0<p (n+1) 1 := by
    apply Finset.card_pos.mpr
    exact ⟨Nat.Partition.indiscrete _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp⟩⟩
  exact Nat.le_antisymm (PartitionFewParts.one _) low

private lemma empty_of_lt (n k : ℕ) (h : n<k) : p n k=0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q hq
  have hcard := (Finset.mem_filter.mp hq).2
  have lb (s : Multiset ℕ) (pos : ∀ x∈s, 0<x) : s.card ≤ s.sum := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons x s ih =>
      have := ih (fun y hy => pos y (by simp [hy]))
      have := pos x (by simp)
      simp; omega
  have := lb q.parts (fun _ => q.parts_pos)
  rw [q.parts_sum,hcard] at this
  omega

theorem bounds (n k : ℕ) :
    n.choose k ≤ (k+1).factorial*p (n+1) (k+1) ∧
      (k+1).factorial*p (n+1) (k+1) ≤ (n+(k+1).choose 2).choose k := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    cases k with
    | zero => simp [one_eq]
    | succ k =>
      by_cases small : n<k+1
      · rw [empty_of_lt _ _ (by omega),Nat.choose_eq_zero_of_lt small]
        simp
      have pos : 0<n := by omega
      have prev := ih (n-1) (by omega) k
      rw [Nat.sub_add_cancel pos] at prev
      have decomp := PartitionRecurrence.split n (k+1) (by omega)
      rw [decomp,mul_add]
      have fac : (k+2).factorial=(k+2)*(k+1).factorial := Nat.factorial_succ _
      have ex : (k+2).choose 2=(k+1)+(k+1).choose 2 := by
        rw [Nat.choose_succ_succ (k+1) 1,Nat.choose_one_right]
      let B := n-1+(k+1).choose 2
      have base : n+(k+2).choose 2 = B+(k+2) := by dsimp [B]; omega
      have topStep := (pascal_segment B (k+2) k).1
      have prevLow := Nat.mul_le_mul_left (k+2) prev.1
      have prevHigh := Nat.mul_le_mul_left (k+2) prev.2
      change _ ≤ _ * _ + _ ∧ _ * _ + _ ≤ (n+(k+2).choose 2).choose (k+1)
      rw [base]
      change _ ≤ (k+2).factorial*p n (k+1)+_ ∧ (k+2).factorial*p n (k+1)+_ ≤ _
      rw [fac,mul_assoc]
      by_cases eq : n=k+1
      · subst n
        rw [Nat.sub_self,empty_of_lt 0 (k+2) (by omega),mul_zero,add_zero]
        have d : p (k+1) (k+1)=1 := by simpa using PartitionBoundary.plateau 0 (k+1) (by omega)
        constructor
        · rw [Nat.choose_self,d,mul_one]
          exact Nat.mul_pos (by omega) (Nat.factorial_pos _)
        · change _ ≤ (k+2)*B.choose k at prevHigh
          exact prevHigh.trans ((Nat.le_add_left _ _).trans topStep)
      · have rest := ih (n-(k+2)) (by omega) (k+1)
        rw [show n-(k+2)+1=n-(k+1) by omega] at rest
        have restUpper : (n-(k+2)+(k+2).choose 2)=B := by dsimp [B]; omega
        rw [restUpper,fac] at rest
        have lowStep := (pascal_segment (n-(k+2)) (k+2) k).2
        rw [Nat.sub_add_cancel (by omega : k+2 ≤ n)] at lowStep
        change _ ≤ _ ∧ _ ≤ _
        constructor
        · omega
        · change _ ≤ (B+(k+2)).choose (k+1)
          change _ ≤ (k+2)*B.choose k at prevHigh
          omega

end PartitionEstimates

/- Bernoulli's inequality separates the two neighboring partition bounds. -/
namespace PartitionPowerGap
open Nat

lemma separate {x y j d : ℕ} (xp : 0<x) (hy : y≤x) (gap : (j+3)*d*(x-y)<2*x) :
    (j+1)*x^d < (j+3)*y^d := by
  have hx : 0<(x:ℝ) := by exact_mod_cast xp
  have hg : ((j:ℝ)+3)*d*((x:ℝ)-y)<2*x := by
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_sub hy] using
      (show (((j+3)*d*(x-y):ℕ):ℝ) < ((2*x:ℕ):ℝ) by exact_mod_cast gap)
  have lb := one_add_mul_sub_le_pow (a:=(y:ℝ)/x) (by linarith [show 0 ≤ (y:ℝ)/x by positivity]) d
  have small : (j:ℝ)+1 < (j+3)*(1+(d:ℝ)*((y:ℝ)/x-1)) := by
    field_simp [hx.ne']
    nlinarith
  have h := small.trans_le (mul_le_mul_of_nonneg_left lb (show (0:ℝ) ≤ j+3 by positivity))
  rw [div_pow,←mul_div_assoc,lt_div_iff₀ (pow_pos hx _)] at h
  exact_mod_cast h

lemma scale (n j : ℕ) (hn : (j+3)^4 ≤ n) :
    (j+1)*(n+(j+3).choose 2)^(2*j+2) < (j+3)*(n-j)^(2*j+2) := by
  have large := (Nat.le_self_pow (by decide : 4≠0) (j+3)).trans hn
  have jn : j≤n := by omega
  have loss : j+(j+3).choose 2 ≤ (j+3)^2 := by
    rw [Nat.choose_two_right]
    have h := Nat.div_le_self ((j+3)*(j+3-1)) 2
    rw [show j+3-1=j+2 by omega] at h ⊢
    nlinarith
  apply separate (by omega) (by omega)
  have eq : n+(j+3).choose 2-(n-j)=j+(j+3).choose 2 := by omega
  rw [eq]
  calc
    (j+3)*(2*j+2)*(j+(j+3).choose 2) ≤ (j+3)*(2*j+2)*(j+3)^2 := Nat.mul_le_mul_left _ loss
    _ < 2*(j+3)^4 := by nlinarith [Nat.zero_le (j^3),Nat.zero_le (j^2),Nat.zero_le j]
    _ ≤ 2*(n+(j+3).choose 2) := by omega

end PartitionPowerGap

/- Strict log-concavity in the number of parts whenever n exceeds (k+1)^4. -/
namespace PartitionSparse
open OMA.S_mo_479729 Nat


private lemma coarse (n j : ℕ) :
    (n+1-j)^j ≤ (j.factorial*(j+1).factorial)*p (n+1) (j+1) ∧
    (j.factorial*(j+1).factorial)*p (n+1) (j+1) ≤ (n+(j+1).choose 2)^j := by
  obtain ⟨lower,upper⟩ := PartitionEstimates.bounds n j
  have lo := Nat.mul_le_mul_left j.factorial lower
  have hi := Nat.mul_le_mul_left j.factorial upper
  rw [←Nat.descFactorial_eq_factorial_mul_choose] at lo hi
  rw [mul_assoc]
  exact ⟨(Nat.pow_sub_le_descFactorial _ _).trans lo,hi.trans (Nat.descFactorial_le_pow _ _)⟩

lemma strict (n j : ℕ) (hn : (j+3)^4 ≤ n) :
    p (n+1) (j+1)*p (n+1) (j+3) < p (n+1) (j+2)^2 := by
  let weight := fun j : ℕ => j.factorial*(j+1).factorial
  let x := n+(j+3).choose 2
  let y := n-j
  let a := p (n+1) (j+1)
  let b := p (n+1) (j+2)
  let c := p (n+1) (j+3)
  have left : weight j*a ≤ x^j :=
    (coarse n j).2.trans (Nat.pow_le_pow_left (Nat.add_le_add_left
      (Nat.choose_le_choose 2 (by omega : j+1 ≤ j+3)) n) j)
  have right : weight (j+2)*c ≤ x^(j+2) := (coarse n (j+2)).2
  have center : y^(j+1) ≤ weight (j+1)*b := by
    simpa only [y,Nat.add_sub_add_right] using (coarse n (j+1)).1
  have prod := Nat.mul_le_mul left right
  rw [←pow_add,show j+(j+2)=2*j+2 by omega] at prod
  have sq := Nat.pow_le_pow_left center 2
  rw [←pow_mul,show (j+1)*2=2*j+2 by omega] at sq
  have sep := (Nat.mul_le_mul_left (j+1) prod).trans_lt ((PartitionPowerGap.scale n j hn).trans_le (Nat.mul_le_mul_left (j+3) sq))
  have ident : (j+1)*weight j*weight (j+2) = (j+3)*(weight (j+1))^2 := by
    simp only [weight,Nat.factorial_succ]
    ring
  have sc : ((j+3)*(weight (j+1))^2)*(a*c) < ((j+3)*(weight (j+1))^2)*b^2 := by
    calc
      ((j+3)*(weight (j+1))^2)*(a*c) = (j+1)*(weight j*a*(weight (j+2)*c)) := by rw [←ident]; ring
      _ < (j+3)*(weight (j+1)*b)^2 := sep
      _ = _ := by ring
  exact Nat.lt_of_mul_lt_mul_left sc

theorem sparse {n k : ℕ} (hk : 2 ≤ k) (hn : (k+1)^4 < n) :
    p n (k-1)*p n (k+1) < p n k^2 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  cases n with
  | zero => omega
  | succ n =>
    have h := strict n j (by rw [show j+3=2+j+1 by omega]; omega)
    rw [show 2+j-1=j+1 by omega,show 2+j+1=j+3 by omega,show 2+j=j+2 by omega]
    exact h

end PartitionSparse

/- The explicit neighboring binomial estimates already prove the complete
three-part column in Sun's range. -/
namespace PartitionThree
open Nat OMA.S_mo_479729

theorem strict {N : ℕ} (hn : 27≤N) : p N 2 * p N 4 < p N 3 ^ 2 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  let a := p (27+m) 2
  let b := p (27+m) 3
  let c := p (27+m) 4
  have upper₂ := (PartitionEstimates.bounds (26+m) 1).2
  have lower₃ := (PartitionEstimates.bounds (26+m) 2).1
  have upper₄ := (PartitionEstimates.bounds (26+m) 3).2
  have lo := Nat.mul_le_mul_left ((2:ℕ).factorial) lower₃
  have hi := Nat.mul_le_mul_left ((3:ℕ).factorial) upper₄
  rw [←Nat.descFactorial_eq_factorial_mul_choose] at lo hi
  norm_num [Nat.choose_one_right,Nat.choose_two_right,Nat.factorial] at upper₂
  norm_num [Nat.descFactorial_succ,Nat.factorial] at lo hi
  have e : 26+m+1=27+m := by omega
  rw [e] at upper₂ lo hi
  change 2*a ≤ _ at upper₂
  change _ ≤ 2*(6*b) at lo
  change 6*(24*c) ≤ _ at hi
  have prod := Nat.mul_le_mul upper₂ hi
  have sq := Nat.pow_le_pow_left lo 2
  change a*c < b^2
  have h2 : 26+m+6-1=m+31 := by omega
  have h3 : 26+m+6-2=m+30 := by omega
  rw [show Nat.choose 4 2 = 6 by decide,h2,h3] at prod
  nlinarith [Nat.zero_le (m^2),Nat.zero_le (m^3),Nat.zero_le (m^4)]

end PartitionThree

namespace OMA.R_mo_479729_R1

open OMA.S_mo_479729

/-- The strict log-concavity theorem of DeSalvo and Pak for the unrestricted partition function. -/
def H1 : Prop :=
  ∀ m : ℕ, 26 ≤ m → Fintype.card (Nat.Partition (m-1)) * Fintype.card (Nat.Partition (m+1)) <
    Fintype.card (Nat.Partition m)^2

/-- Sun's inequality in the range where the number of parts constrains at least one count. -/
def H2 : Prop :=
  ∀ n k : ℕ, 27 ≤ n → 4 ≤ k → k ≤ n-26 → 2*k ≤ n+1 → n ≤ (k+1)^4 →
    p n (k-1)*p n (k+1) < p n k^2

lemma first (n : ℕ) (hn : 0<n) : p n 0 * p n 2 < p n 1^2 := by
  classical
  have no : p n 0 = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro q h
    have hc := (Finset.mem_filter.mp h).2
    have he := Multiset.card_eq_zero.mp hc
    have := q.parts_sum
    rw [he,Multiset.sum_zero] at this
    omega
  have pos : 0 < p n 1 := by
    apply Finset.card_pos.mpr
    exact ⟨Nat.Partition.indiscrete n,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [Nat.Partition.indiscrete_parts hn.ne']⟩⟩
  rw [no,zero_mul]
  exact pow_pos pos _

theorem main : H1 → H2 → type_of% @OMA.S_mo_479729.main := by
  intro total central n k hn hk hupper
  by_cases one : k=1
  · subst k
    simpa using first n (by omega)
  by_cases two : k=2
  · subst k
    simpa using PartitionFewParts.strict_two (n:=n) (by omega)
  by_cases three : k=3
  · subst k
    simpa using PartitionThree.strict (N:=n) hn
  by_cases sparse : (k+1)^4 < n
  · exact PartitionSparse.sparse (by omega) sparse
  by_cases low : 2*k ≤ n+1
  · exact central n k hn (by omega) hupper low (by omega)
  let m := n-k
  have pe (j : ℕ) (hj : j ≤ n) (h : n-j ≤ j) :
      p n j = Fintype.card (Nat.Partition (n-j)) := by
    simpa only [Nat.sub_add_cancel hj] using PartitionBoundary.plateau (n-j) j h
  rw [pe (k-1) (by omega) (by omega),pe (k+1) (by omega) (by omega),pe k (by omega) (by omega)]
  rw [show n-(k-1)=m+1 by dsimp [m]; omega,show n-(k+1)=m-1 by dsimp [m]; omega,mul_comm]
  exact total m (by dsimp [m]; omega)

end OMA.R_mo_479729_R1
