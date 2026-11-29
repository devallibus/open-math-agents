import OMAStatements.S_wp_thomson_problem

/-!
# Thomson problem for `N = 2, 3, 4`

Lower bound.  For unit vectors `x_i`, `dist (x_i) (x_j) ^ 2 = 2 - 2 * inner (x_i) (x_j)` and
`0 ≤ ‖∑ x_i‖ ^ 2 = N + 2 * ∑_{i<j} inner (x_i) (x_j)`, so `∑_{i<j} dist ^ 2 ≤ N ^ 2`.
The tangent line inequality `1 / a ≥ (3 * c ^ 2 - a ^ 2) / (2 * c ^ 3)`, which is
`(a - c) ^ 2 * (a + 2 * c) ≥ 0`, applied with `c ^ 2 = 2 * N / (N - 1)` to every pair then gives
the bound.  The bound is attained by antipodal points, an equilateral triangle on a great circle
and a regular tetrahedron.
-/

open OMA.S_wp_thomson_problem

namespace OMA.ThomsonAux

/-- Squared distance of two unit vectors. -/
lemma dist_sq (u v : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    dist u v ^ 2 = 2 - 2 * inner ℝ u v := by
  rw [dist_eq_norm, norm_sub_sq_real, hu, hv]; ring

/-- Tangent line bound at `c = 2`. -/
lemma tan2 (a : ℝ) (ha : 0 < a) : (12 - a ^ 2) / 16 ≤ 1 / a := by
  rw [div_le_div_iff₀ (by norm_num) ha]
  nlinarith [mul_nonneg (sq_nonneg (a - 2)) (by linarith : (0 : ℝ) ≤ a + 4)]

/-- Tangent line bound at `c = s = √3`. -/
lemma tan3 (a s : ℝ) (ha : 0 < a) (hs : 0 < s) (h : s ^ 2 = 3) :
    (9 - a ^ 2) * s / 18 ≤ 1 / a := by
  rw [div_le_div_iff₀ (by norm_num) ha]
  have key : 0 ≤ s * ((a - s) ^ 2 * (a + 2 * s)) := by positivity
  have e : s * ((a - s) ^ 2 * (a + 2 * s)) = s * a ^ 3 - 9 * s * a + 18 := by
    linear_combination (-3 * a * s + 2 * (s ^ 2 + 3)) * h
  nlinarith [key, e]

/-- Tangent line bound at `c = 2 * s / 3` with `s = √6`. -/
lemma tan4 (a s : ℝ) (ha : 0 < a) (hs : 0 < s) (h : s ^ 2 = 6) :
    (8 - a ^ 2) * (3 * s) / 64 ≤ 1 / a := by
  rw [div_le_div_iff₀ (by norm_num) ha]
  have key : 0 ≤ 3 * s * ((a - 2 * s / 3) ^ 2 * (a + 4 * s / 3)) := by positivity
  have e : 3 * s * ((a - 2 * s / 3) ^ 2 * (a + 4 * s / 3))
      = 3 * s * a ^ 3 - 24 * s * a + 64 := by
    linear_combination (-4 * s * a + 16 / 9 * (s ^ 2 + 6)) * h
  nlinarith [key, e]

lemma lower2 (x : Fin 2 → EuclideanSpace ℝ (Fin 3)) (hx : IsConfig x) : 1 / 2 ≤ energy x := by
  obtain ⟨hinj, hn⟩ := hx
  have e : energy x = 1 / dist (x 0) (x 1) := by
    simp [energy, Fin.sum_univ_two]
  have p01 : 0 < dist (x 0) (x 1) := dist_pos.mpr (hinj.ne (by decide))
  have t01 := tan2 _ p01
  rw [dist_sq (x 0) (x 1) (hn 0) (hn 1)] at t01
  have hs : 0 ≤ ‖x 0 + x 1‖ ^ 2 := sq_nonneg _
  simp only [norm_add_sq_real, hn] at hs
  rw [e]
  linarith

lemma lower3 (x : Fin 3 → EuclideanSpace ℝ (Fin 3)) (hx : IsConfig x) :
    Real.sqrt 3 ≤ energy x := by
  obtain ⟨hinj, hn⟩ := hx
  have e : energy x = 1 / dist (x 0) (x 1) + 1 / dist (x 0) (x 2) + 1 / dist (x 1) (x 2) := by
    simp [energy, Fin.sum_univ_three]
  have hs0 : 0 < Real.sqrt 3 := by positivity
  have hs2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have p01 : 0 < dist (x 0) (x 1) := dist_pos.mpr (hinj.ne (by decide))
  have p02 : 0 < dist (x 0) (x 2) := dist_pos.mpr (hinj.ne (by decide))
  have p12 : 0 < dist (x 1) (x 2) := dist_pos.mpr (hinj.ne (by decide))
  have t01 := tan3 _ _ p01 hs0 hs2
  have t02 := tan3 _ _ p02 hs0 hs2
  have t12 := tan3 _ _ p12 hs0 hs2
  rw [dist_sq (x 0) (x 1) (hn 0) (hn 1)] at t01
  rw [dist_sq (x 0) (x 2) (hn 0) (hn 2)] at t02
  rw [dist_sq (x 1) (x 2) (hn 1) (hn 2)] at t12
  have hs : 0 ≤ ‖x 0 + x 1 + x 2‖ ^ 2 := sq_nonneg _
  simp only [norm_add_sq_real, inner_add_left, hn] at hs
  rw [e]
  nlinarith [mul_nonneg hs0.le hs]

lemma lower4 (x : Fin 4 → EuclideanSpace ℝ (Fin 3)) (hx : IsConfig x) :
    3 * Real.sqrt 6 / 2 ≤ energy x := by
  obtain ⟨hinj, hn⟩ := hx
  have e : energy x = 1 / dist (x 0) (x 1) + 1 / dist (x 0) (x 2) + 1 / dist (x 0) (x 3)
      + 1 / dist (x 1) (x 2) + 1 / dist (x 1) (x 3) + 1 / dist (x 2) (x 3) := by
    simp [energy, Fin.sum_univ_four]
    ring
  have hs0 : 0 < Real.sqrt 6 := by positivity
  have hs2 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have p01 : 0 < dist (x 0) (x 1) := dist_pos.mpr (hinj.ne (by decide))
  have p02 : 0 < dist (x 0) (x 2) := dist_pos.mpr (hinj.ne (by decide))
  have p03 : 0 < dist (x 0) (x 3) := dist_pos.mpr (hinj.ne (by decide))
  have p12 : 0 < dist (x 1) (x 2) := dist_pos.mpr (hinj.ne (by decide))
  have p13 : 0 < dist (x 1) (x 3) := dist_pos.mpr (hinj.ne (by decide))
  have p23 : 0 < dist (x 2) (x 3) := dist_pos.mpr (hinj.ne (by decide))
  have t01 := tan4 _ _ p01 hs0 hs2
  have t02 := tan4 _ _ p02 hs0 hs2
  have t03 := tan4 _ _ p03 hs0 hs2
  have t12 := tan4 _ _ p12 hs0 hs2
  have t13 := tan4 _ _ p13 hs0 hs2
  have t23 := tan4 _ _ p23 hs0 hs2
  rw [dist_sq (x 0) (x 1) (hn 0) (hn 1)] at t01
  rw [dist_sq (x 0) (x 2) (hn 0) (hn 2)] at t02
  rw [dist_sq (x 0) (x 3) (hn 0) (hn 3)] at t03
  rw [dist_sq (x 1) (x 2) (hn 1) (hn 2)] at t12
  rw [dist_sq (x 1) (x 3) (hn 1) (hn 3)] at t13
  rw [dist_sq (x 2) (x 3) (hn 2) (hn 3)] at t23
  have hs : 0 ≤ ‖x 0 + x 1 + x 2 + x 3‖ ^ 2 := sq_nonneg _
  simp only [norm_add_sq_real, inner_add_left, hn] at hs
  rw [e]
  nlinarith [mul_nonneg hs0.le hs]

/-- Norm of an explicit point. -/
lemma norm3 (a b c : ℝ) :
    ‖(!₂[a, b, c] : EuclideanSpace ℝ (Fin 3))‖ = Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]

/-- Distance of two explicit points. -/
lemma dist3 (a b c a' b' c' : ℝ) :
    dist (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) !₂[a', b', c']
      = Real.sqrt ((a - a') ^ 2 + (b - b') ^ 2 + (c - c') ^ 2) := by
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_three, Real.dist_eq, sq_abs]

lemma sqrt_eq_of (y c : ℝ) (hc : 0 ≤ c) (h : y = c ^ 2) : Real.sqrt y = c := by
  rw [h, Real.sqrt_sq hc]

/-- An equidistant family of unit vectors is a configuration with an explicit energy. -/
lemma config_of {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) (c : ℝ) (hc : 0 < c)
    (hn : ∀ i, ‖x i‖ = 1) (hd : ∀ i j, i < j → dist (x i) (x j) = c) :
    IsConfig x ∧ energy x = ∑ i : Fin N, ∑ j : Fin N, if i < j then 1 / c else 0 := by
  refine ⟨⟨?_, hn⟩, ?_⟩
  · intro i j h
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · have := hd i j h1
      rw [h, dist_self] at this
      linarith
    · have := hd j i h1
      rw [h, dist_self] at this
      linarith
  · unfold energy
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    split_ifs with h
    · rw [hd i j h]
    · rfl

lemma exists2 : ∃ x : Fin 2 → EuclideanSpace ℝ (Fin 3), IsConfig x ∧ energy x = 1 / 2 := by
  have n0 : ‖(!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    rw [norm3]; exact sqrt_eq_of _ _ (by norm_num) (by norm_num)
  have n1 : ‖(!₂[-1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    rw [norm3]; exact sqrt_eq_of _ _ (by norm_num) (by norm_num)
  have d01 : dist (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) !₂[-1, 0, 0] = 2 := by
    rw [dist3]; exact sqrt_eq_of _ _ (by norm_num) (by norm_num)
  obtain ⟨hcfg, he⟩ := config_of ![!₂[1, 0, 0], !₂[-1, 0, 0]] 2 (by norm_num)
    (by
      intro i
      fin_cases i
      · exact n0
      · exact n1)
    (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact d01 | exact absurd hij (by decide))
  refine ⟨_, hcfg, ?_⟩
  rw [he]
  simp [Fin.sum_univ_two]

lemma exists3 :
    ∃ x : Fin 3 → EuclideanSpace ℝ (Fin 3), IsConfig x ∧ energy x = Real.sqrt 3 := by
  have hs0 : 0 < Real.sqrt 3 := by positivity
  have hs2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have n0 : ‖(!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    rw [norm3]; exact sqrt_eq_of _ _ (by norm_num) (by norm_num)
  have n1 : ‖(!₂[-1 / 2, Real.sqrt 3 / 2, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    rw [norm3]
    exact sqrt_eq_of _ _ (by norm_num) (by linear_combination (1 / 4) * hs2)
  have n2 : ‖(!₂[-1 / 2, -(Real.sqrt 3 / 2), 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    rw [norm3]
    exact sqrt_eq_of _ _ (by norm_num) (by linear_combination (1 / 4) * hs2)
  have d01 : dist (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))
      !₂[-1 / 2, Real.sqrt 3 / 2, 0] = Real.sqrt 3 := by
    rw [dist3]
    exact sqrt_eq_of _ _ hs0.le (by linear_combination (-3 / 4) * hs2)
  have d02 : dist (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))
      !₂[-1 / 2, -(Real.sqrt 3 / 2), 0] = Real.sqrt 3 := by
    rw [dist3]
    exact sqrt_eq_of _ _ hs0.le (by linear_combination (-3 / 4) * hs2)
  have d12 : dist (!₂[-1 / 2, Real.sqrt 3 / 2, 0] : EuclideanSpace ℝ (Fin 3))
      !₂[-1 / 2, -(Real.sqrt 3 / 2), 0] = Real.sqrt 3 := by
    rw [dist3]
    exact sqrt_eq_of _ _ hs0.le (by ring)
  obtain ⟨hcfg, he⟩ := config_of
    ![!₂[1, 0, 0], !₂[-1 / 2, Real.sqrt 3 / 2, 0], !₂[-1 / 2, -(Real.sqrt 3 / 2), 0]]
    (Real.sqrt 3) hs0
    (by
      intro i
      fin_cases i
      · exact n0
      · exact n1
      · exact n2)
    (by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | exact d01 | exact d02 | exact d12 | exact absurd hij (by decide))
  refine ⟨_, hcfg, ?_⟩
  rw [he]
  have h1 : 1 / Real.sqrt 3 = Real.sqrt 3 / 3 := by
    rw [div_eq_div_iff hs0.ne' (by norm_num)]
    linear_combination -hs2
  simp only [Fin.sum_univ_three, h1]
  simp
  ring

lemma exists4 :
    ∃ x : Fin 4 → EuclideanSpace ℝ (Fin 3), IsConfig x ∧ energy x = 3 * Real.sqrt 6 / 2 := by
  have hr2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 6 := by positivity
  have hs2 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hc : (0 : ℝ) < 2 * Real.sqrt 6 / 3 := by positivity
  have n0 : ‖(!₂[Real.sqrt 3 / 3, Real.sqrt 3 / 3, Real.sqrt 3 / 3] :
      EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    rw [norm3]
    exact sqrt_eq_of _ _ (by norm_num) (by linear_combination (1 / 3) * hr2)
  have n1 : ‖(!₂[Real.sqrt 3 / 3, -(Real.sqrt 3 / 3), -(Real.sqrt 3 / 3)] :
      EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    rw [norm3]
    exact sqrt_eq_of _ _ (by norm_num) (by linear_combination (1 / 3) * hr2)
  have n2 : ‖(!₂[-(Real.sqrt 3 / 3), Real.sqrt 3 / 3, -(Real.sqrt 3 / 3)] :
      EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    rw [norm3]
    exact sqrt_eq_of _ _ (by norm_num) (by linear_combination (1 / 3) * hr2)
  have n3 : ‖(!₂[-(Real.sqrt 3 / 3), -(Real.sqrt 3 / 3), Real.sqrt 3 / 3] :
      EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    rw [norm3]
    exact sqrt_eq_of _ _ (by norm_num) (by linear_combination (1 / 3) * hr2)
  have d01 : dist (!₂[Real.sqrt 3 / 3, Real.sqrt 3 / 3, Real.sqrt 3 / 3] :
      EuclideanSpace ℝ (Fin 3))
      !₂[Real.sqrt 3 / 3, -(Real.sqrt 3 / 3), -(Real.sqrt 3 / 3)] = 2 * Real.sqrt 6 / 3 := by
    rw [dist3]
    exact sqrt_eq_of _ _ hc.le (by linear_combination (8 / 9) * hr2 - (4 / 9) * hs2)
  have d02 : dist (!₂[Real.sqrt 3 / 3, Real.sqrt 3 / 3, Real.sqrt 3 / 3] :
      EuclideanSpace ℝ (Fin 3))
      !₂[-(Real.sqrt 3 / 3), Real.sqrt 3 / 3, -(Real.sqrt 3 / 3)] = 2 * Real.sqrt 6 / 3 := by
    rw [dist3]
    exact sqrt_eq_of _ _ hc.le (by linear_combination (8 / 9) * hr2 - (4 / 9) * hs2)
  have d03 : dist (!₂[Real.sqrt 3 / 3, Real.sqrt 3 / 3, Real.sqrt 3 / 3] :
      EuclideanSpace ℝ (Fin 3))
      !₂[-(Real.sqrt 3 / 3), -(Real.sqrt 3 / 3), Real.sqrt 3 / 3] = 2 * Real.sqrt 6 / 3 := by
    rw [dist3]
    exact sqrt_eq_of _ _ hc.le (by linear_combination (8 / 9) * hr2 - (4 / 9) * hs2)
  have d12 : dist (!₂[Real.sqrt 3 / 3, -(Real.sqrt 3 / 3), -(Real.sqrt 3 / 3)] :
      EuclideanSpace ℝ (Fin 3))
      !₂[-(Real.sqrt 3 / 3), Real.sqrt 3 / 3, -(Real.sqrt 3 / 3)] = 2 * Real.sqrt 6 / 3 := by
    rw [dist3]
    exact sqrt_eq_of _ _ hc.le (by linear_combination (8 / 9) * hr2 - (4 / 9) * hs2)
  have d13 : dist (!₂[Real.sqrt 3 / 3, -(Real.sqrt 3 / 3), -(Real.sqrt 3 / 3)] :
      EuclideanSpace ℝ (Fin 3))
      !₂[-(Real.sqrt 3 / 3), -(Real.sqrt 3 / 3), Real.sqrt 3 / 3] = 2 * Real.sqrt 6 / 3 := by
    rw [dist3]
    exact sqrt_eq_of _ _ hc.le (by linear_combination (8 / 9) * hr2 - (4 / 9) * hs2)
  have d23 : dist (!₂[-(Real.sqrt 3 / 3), Real.sqrt 3 / 3, -(Real.sqrt 3 / 3)] :
      EuclideanSpace ℝ (Fin 3))
      !₂[-(Real.sqrt 3 / 3), -(Real.sqrt 3 / 3), Real.sqrt 3 / 3] = 2 * Real.sqrt 6 / 3 := by
    rw [dist3]
    exact sqrt_eq_of _ _ hc.le (by linear_combination (8 / 9) * hr2 - (4 / 9) * hs2)
  obtain ⟨hcfg, he⟩ := config_of
    ![!₂[Real.sqrt 3 / 3, Real.sqrt 3 / 3, Real.sqrt 3 / 3],
      !₂[Real.sqrt 3 / 3, -(Real.sqrt 3 / 3), -(Real.sqrt 3 / 3)],
      !₂[-(Real.sqrt 3 / 3), Real.sqrt 3 / 3, -(Real.sqrt 3 / 3)],
      !₂[-(Real.sqrt 3 / 3), -(Real.sqrt 3 / 3), Real.sqrt 3 / 3]]
    (2 * Real.sqrt 6 / 3) hc
    (by
      intro i
      fin_cases i
      · exact n0
      · exact n1
      · exact n2
      · exact n3)
    (by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
          | exact d01 | exact d02 | exact d03 | exact d12 | exact d13 | exact d23
          | exact absurd hij (by decide))
  refine ⟨_, hcfg, ?_⟩
  rw [he]
  have h1 : 1 / (2 * Real.sqrt 6 / 3) = Real.sqrt 6 / 4 := by
    rw [div_eq_div_iff hc.ne' (by norm_num)]
    linear_combination (-2 / 3) * hs2
  simp only [Fin.sum_univ_four, h1]
  simp
  ring

end OMA.ThomsonAux

theorem OMA.solution : type_of% @OMA.S_wp_thomson_problem.main :=
  ⟨⟨OMA.ThomsonAux.exists2, OMA.ThomsonAux.lower2⟩,
    ⟨OMA.ThomsonAux.exists3, OMA.ThomsonAux.lower3⟩,
    ⟨OMA.ThomsonAux.exists4, OMA.ThomsonAux.lower4⟩⟩
