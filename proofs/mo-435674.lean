import OMAStatements.S_mo_435674
import Mathlib
open OMA.S_mo_435674 Filter
open scoped Filter
namespace Parq
private def e (n : ℤ) : L ≃ₗ[ℤ] L where
  toFun x := (n*(x.1-n*x.2)+x.2,x.1-n*x.2)
  invFun y := (y.2+n*(y.1-n*y.2),y.1-n*y.2)
  left_inv x := by ext <;> dsimp <;> ring
  right_inv x := by ext <;> dsimp <;> ring
  map_add' x y := by ext <;> dsimp <;> ring
  map_smul' r x := by ext <;> dsimp <;> ring
private theorem avoid (a b x y : L) (h : x ≠ y) : ∀ᶠ n : ℤ in atTop, e n b + (x - e n a) ≠ y := by
  by_cases hab : a = b
  · subst b; filter_upwards [] with n; simpa using h
  by_cases hs : b.2 = a.2
  · have hf : b.1 ≠ a.1 := by intro hh; exact hab (Prod.ext hh.symm hs.symm)
    filter_upwards [eventually_gt_atTop (|(y.1-x.1)|)] with n hn he
    have hn0 := le_trans (abs_nonneg _) hn.le
    have hh := congrArg Prod.fst he
    change n*(b.1-n*b.2)+b.2+(x.1-(n*(a.1-n*a.2)+a.2)) = y.1 at hh
    rw [hs] at hh
    have eq : n*(b.1-a.1) = y.1-x.1 := by linarith only [hh]
    have hd := congrArg abs eq
    rw [abs_mul, abs_of_nonneg hn0] at hd
    have hp : 1 ≤ |b.1-a.1| := by have := abs_pos.mpr (sub_ne_zero.mpr hf); omega
    nlinarith [mul_nonneg hn0 (show 0 ≤ |b.1-a.1|-1 by omega)]
  · filter_upwards [eventually_gt_atTop (|(b.1-a.1+x.2-y.2)|)] with n hn he
    have hn0 := le_trans (abs_nonneg _) hn.le
    have hh := congrArg Prod.snd he
    change b.1-n*b.2+(x.2-(a.1-n*a.2)) = y.2 at hh
    have eq : n*(b.2-a.2) = b.1-a.1+x.2-y.2 := by linarith only [hh]
    have hd := congrArg abs eq
    rw [abs_mul, abs_of_nonneg hn0] at hd
    have hp : 1 ≤ |b.2-a.2| := by have := abs_pos.mpr (sub_ne_zero.mpr hs); omega
    nlinarith [mul_nonneg hn0 (show 0 ≤ |b.2-a.2|-1 by omega)]
private theorem place (T F : Finset L) (ht : T.Nonempty) (x : L) (hx : x ∉ F) : ∃ P, Copy T P ∧ x ∈ P ∧ Disjoint P F := by
  obtain ⟨a,ha⟩ := ht
  have ev : ∀ᶠ n : ℤ in atTop, ∀ b ∈ T, ∀ y ∈ F, e n b + (x-e n a) ≠ y := by
    apply (Finset.eventually_all _).2; intro b hb; apply (Finset.eventually_all _).2; intro y hy; apply avoid; rintro rfl; contradiction
  obtain ⟨n,hn⟩ := ev.exists
  refine ⟨_, ⟨e n,x-e n a,rfl⟩, Finset.mem_image.mpr ⟨a,ha,by abel⟩, Finset.disjoint_left.mpr ?_⟩
  intro y hy hF; obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy; exact hn b hb _ hF rfl
set_option maxHeartbeats 800000 in
private theorem cover (T : Finset L) (ht : T.Nonempty) : Tiles T := by
  classical
  let p := (Denumerable.eqv L).symm
  let step (n : ℕ) (S : Finset (Finset L)) := if h : p n ∈ S.biUnion id then S else insert (place T _ ht (p n) h).choose S
  let S : ℕ → Finset (Finset L) := Nat.rec ∅ step
  have mono : Monotone S := monotone_nat_of_le_succ (by intro n; change S n ⊆ step n (S n); unfold step; split <;> simp)
  have inv : ∀ n, (∀ P ∈ S n, Copy T P) ∧ ∀ P ∈ S n, ∀ Q ∈ S n, P ≠ Q → Disjoint P Q := by
    intro n; induction n with
    | zero => simp [S]
    | succ n ih =>
      change (∀ P ∈ step n (S n), _) ∧ ∀ P ∈ step n (S n), ∀ Q ∈ step n (S n), _
      unfold step; split
      · exact ih
      · rename_i h
        have spec := (place T _ ht (p n) h).choose_spec
        have d : ∀ Q ∈ S n, Disjoint (place T _ ht (p n) h).choose Q := by intro Q hQ; exact spec.2.2.mono_right (Finset.subset_biUnion_of_mem id hQ)
        simp only [Finset.mem_insert]; constructor
        · rintro P (rfl|hP); exact spec.1; exact ih.1 P hP
        · rintro P (rfl|hP) Q (rfl|hQ) hne
          · exact (hne rfl).elim
          · exact d Q hQ
          · exact (d P hP).symm
          · exact ih.2 P hP Q hQ hne
  have covered (n : ℕ) : ∃ P ∈ S (n+1), p n ∈ P := by
    change ∃ P ∈ step n (S n), p n ∈ P
    unfold step; split
    · rename_i h; exact (Finset.mem_biUnion (t := id)).mp h
    · rename_i h; exact ⟨_,Finset.mem_insert_self _ _,(place T _ ht (p n) h).choose_spec.2.1⟩
  refine ⟨{P | ∃ n, P ∈ S n}, ?_, ?_⟩
  · rintro P ⟨n,hn⟩; exact (inv n).1 P hn
  · intro x
    obtain ⟨n,rfl⟩ := p.surjective x
    obtain ⟨P,hP,hxP⟩ := covered n
    refine ⟨P, ⟨⟨n+1,hP⟩,hxP⟩, ?_⟩; rintro Q ⟨⟨m,hQ⟩,hxQ⟩; by_contra hn
    have hQ' : Q ∈ S (max m (n+1)) := mono (le_max_left m (n+1)) hQ
    have hP' : P ∈ S (max m (n+1)) := mono (le_max_right m (n+1)) hP
    exact Finset.disjoint_left.mp ((inv _).2 Q hQ' P hP' hn) hxQ hxP
end Parq
theorem OMA.solution : type_of% @OMA.S_mo_435674.main := by
  exact ⟨fun _ => true, Computable.const _, fun T ht => ⟨fun _ => Parq.cover T ht, fun _ => rfl⟩⟩
