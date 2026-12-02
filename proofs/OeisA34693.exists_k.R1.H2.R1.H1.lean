import OMAReductions.R_OeisA34693_exists_k_R1_H2_R1
import Mathlib

/-! Each `2000 < n ≤ 5000` is settled by a witness from a fixed list; `first` tries them in
order of coverage and `norm_num` checks primality. -/

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_OeisA34693_exists_k_R1_H2_R1.H1 := by
  intro n h0 hN
  interval_cases n <;> first
    | (refine⟨30,?_,?_⟩<;>norm_num<;>done)
    | (refine⟨210,?_,?_⟩<;>norm_num<;>done)
    | (refine⟨60,?_,?_⟩<;>norm_num<;>done)
    | (refine⟨150,?_,?_⟩<;>norm_num<;>done)
    | (refine⟨42,?_,?_⟩<;>norm_num<;>done)
    | (refine⟨6,?_,?_⟩<;>norm_num<;>done)
    | (refine⟨330,?_,?_⟩<;>norm_num<;>done)
    | (refine⟨120,?_,?_⟩<;>norm_num<;>done)
    | (refine⟨300,?_,?_⟩<;>norm_num<;>done)
    | (refine⟨420,?_,?_⟩<;>norm_num<;>done)
    | (refine⟨114,?_,?_⟩<;>norm_num<;>done)
    | (refine⟨462,?_,?_⟩<;>norm_num<;>done)
    | (refine⟨90,?_,?_⟩<;>norm_num<;>done)
    | (refine⟨180,?_,?_⟩<;>norm_num<;>done)
    | (refine⟨2,?_,?_⟩<;>norm_num<;>done)
