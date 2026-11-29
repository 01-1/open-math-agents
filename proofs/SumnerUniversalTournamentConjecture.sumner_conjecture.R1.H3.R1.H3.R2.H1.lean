import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R2

/-!
Step SumnerUniversalTournamentConjecture.sumner_conjecture.R1.H3.R1.H3.R2.H1:
every path-heart oriented tree (a directed path heart of any length, every path vertex with a
neighbour off the path) embeds in every tournament on 2n - 2 vertices. Proved in the reduction
file itself (`embeds_path_heart`, median order + greedy interval embeddings).
Credit: @Stefano299
-/

theorem OMA.solution : OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R2.H1 :=
  OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R2.path_heart_branch
