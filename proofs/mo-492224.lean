import OMAStatements.S_mo_492224
import Mathlib
open CategoryTheory CategoryTheory.Limits
private abbrev T := Profinite.of (ℕ → Bool)
private def shift (n : ℕ) : T ⟶ T := CompHausLike.ofHom _ ⟨fun x i => x (i+n), continuous_pi fun i => continuous_apply _⟩
private def D : ℕ ⥤ Profinite.{0} where
 obj _ := T
 map {i j} _ := shift (j-i)
 map_id := by intro i; ext x n; change x (n+(i-i)) = x n; simp
 map_comp := by
  intro i j k a b
  have hij : i ≤ j := leOfHom a
  have hjk : j ≤ k := leOfHom b
  ext x n
  change x (n + (k-i)) = x (n + (k-j) + (j-i))
  congr 1
  omega
private abbrev S := Profinite.of (OnePoint ℕ)
private instance : DecidableEq (OnePoint ℕ) := inferInstanceAs (DecidableEq (Option ℕ))
private def spike : S ⟶ T := CompHausLike.ofHom _ ⟨fun (x : OnePoint ℕ) (n : ℕ) => decide (x = OnePoint.some n), by
 apply continuous_pi; intro n
 have ho : IsOpen ({OnePoint.some n} : Set (OnePoint ℕ)) := by
  apply (OnePoint.isOpen_iff_of_notMem (by simp)).2; exact isOpen_discrete _
 apply (continuous_bool_rng true).2
 have he : (fun (x : OnePoint ℕ) => decide (x = OnePoint.some n)) ⁻¹' {true} = {OnePoint.some n} := by ext; simp
 rw [he]; exact ⟨isClosed_singleton,ho⟩⟩
private def zeroMap : S ⟶ T := CompHausLike.ofHom _ ⟨fun _ _ => false, continuous_const⟩
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_492224.main) := by
 intro H
 let F := D ⋙ forget₂ Profinite TopCat
 let c := colimit.cocone F
 have eqn : (forget₂ Profinite TopCat).map spike ≫ c.ι.app 0 = (forget₂ Profinite TopCat).map zeroMap ≫ c.ι.app 0 := by
  ext x
  induction x using OnePoint.rec with
  | infty =>
    apply congrArg (c.ι.app 0)
    funext i
    change decide (OnePoint.infty = OnePoint.some i) = false
    simp
  | coe n =>
   let a : 0 ⟶ n+1 := homOfLE (by omega)
   have w := c.w a
   change c.ι.app 0 (spike (OnePoint.some n)) = c.ι.app 0 (zeroMap (OnePoint.some n))
   have hs : F.map a (spike (OnePoint.some n)) = F.map a (zeroMap (OnePoint.some n)) := by
    funext i
    change decide (OnePoint.some n = OnePoint.some (i+(n+1-0))) = false
    simp only [decide_eq_false_iff_not, OnePoint.coe_eq_coe]; omega
   exact (ConcreteCategory.congr_hom w _).symm.trans ((congrArg (c.ι.app (n+1)) hs).trans (ConcreteCategory.congr_hom w _))
 obtain ⟨k,a,b,e⟩ := (H ℕ D S c (colimit.isColimit F)).2 0 0 spike zeroMap eqn
 have bad := congrFun (ConcreteCategory.congr_hom e (OnePoint.some k)) 0
 change decide (OnePoint.some k = OnePoint.some (0+(k-0))) = false at bad
 simp at bad
