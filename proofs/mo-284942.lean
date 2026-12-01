import OMAStatements.S_mo_284942

theorem OMA.solution : type_of% @OMA.S_mo_284942.main := by
  intro A _ hloc
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  obtain ⟨M, hM, hPM⟩ := Ideal.exists_le_maximal P hP.ne_top
  have hJ := hloc M
  let Rl := Localization.AtPrime M
  have hdisj : Disjoint (M.primeCompl : Set A) P := by
    rw [Set.disjoint_left]
    intro a ha haP
    exact ha (hPM haP)
  have hP' : (Ideal.map (algebraMap A Rl) P).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint M.primeCompl Rl P hP hdisj
  have hjac := (isJacobsonRing_iff_prime_eq.mp hJ) _ hP'
  rw [IsLocalRing.jacobson_eq_maximalIdeal _ hP'.ne_top] at hjac
  have hcomap := IsLocalization.comap_map_of_isPrime_disjoint M.primeCompl Rl hP hdisj
  rw [← hjac, Localization.AtPrime.comap_maximalIdeal] at hcomap
  rw [← hcomap]
  exact Ideal.jacobson_eq_self_of_isMaximal
