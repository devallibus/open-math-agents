import OMAStatements.S_oeis_a278212

namespace A278212Proof

open OMA.S_oeis_a278212

def ValidDir (d : ℤ × ℤ) : Prop :=
  d ≠ (0, 0) ∧ -1 ≤ d.1 ∧ d.1 ≤ 1 ∧ -1 ≤ d.2 ∧ d.2 ≤ 1

lemma bishopDirs_valid : ∀ d ∈ bishopDirs, ValidDir d := by
  intro d hd
  simp only [bishopDirs, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl <;> refine ⟨by decide, by omega, by omega, by omega, by omega⟩

lemma queenDirs_valid : ∀ d ∈ queenDirs, ValidDir d := by
  intro d hd
  simp only [queenDirs, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by decide, by omega, by omega, by omega, by omega⟩

lemma bishopDirs_card : bishopDirs.card = 4 := by decide
lemma queenDirs_card : queenDirs.card = 8 := by decide

lemma mem_board_iff (n : ℕ) (p : ℤ × ℤ) :
    p ∈ board n ↔ 0 ≤ p.1 ∧ p.1 < n ∧ 0 ≤ p.2 ∧ p.2 < n := by
  simp [board, Finset.mem_product, Finset.mem_Ico, and_assoc]

lemma card_board (n : ℕ) : (board n).card = n * n := by
  simp [board, Finset.card_product]

/-- Backward-ray reachability indicator: square `x` is empty and has some piece behind it along `-d`. -/
def reach (n : ℕ) (S : Finset (ℤ × ℤ)) (x d : ℤ × ℤ) : Prop :=
  x ∉ S ∧ ∃ k ∈ Finset.Icc (1 : ℤ) n, (x.1 - k * d.1, x.2 - k * d.2) ∈ S

noncomputable instance (n : ℕ) (S : Finset (ℤ × ℤ)) (x d : ℤ × ℤ) : Decidable (reach n S x d) := by
  unfold reach
  infer_instance

/-- Section 1: Exact backward-ray reformulation of `moves`. -/
lemma moves_dir_eq_card_reach (n : ℕ) (S : Finset (ℤ × ℤ)) (d : ℤ × ℤ) :
    ∑ p ∈ S, ((Finset.Icc (1 : ℤ) n).filter (fun k =>
      (p.1 + k * d.1, p.2 + k * d.2) ∈ board n ∧
      ∀ j ∈ Finset.Icc (1 : ℤ) k, (p.1 + j * d.1, p.2 + j * d.2) ∉ S)).card =
    ((board n).filter (fun x => reach n S x d)).card := by
  rw [← Finset.card_sigma]
  refine Finset.card_bij
    (fun pk _ => (pk.1.1 + pk.2 * d.1, pk.1.2 + pk.2 * d.2)) ?_ ?_ ?_
  · intro ⟨p, k⟩ hpk
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hpk
    rcases hpk with ⟨hpS, ⟨⟨hk1, hkn⟩, hxb, hclear⟩⟩
    refine Finset.mem_filter.mpr ⟨hxb, ?_, k, Finset.mem_Icc.mpr ⟨hk1, hkn⟩, ?_⟩
    · exact hclear k ⟨hk1, le_rfl⟩
    · simpa [add_sub_cancel_right] using hpS
  · intro ⟨p1, k1⟩ h1 ⟨p2, k2⟩ h2 heq
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at h1 h2
    have hx : p1.1 + k1 * d.1 = p2.1 + k2 * d.1 := congrArg Prod.fst heq
    have hy : p1.2 + k1 * d.2 = p2.2 + k2 * d.2 := congrArg Prod.snd heq
    rcases lt_trichotomy k1 k2 with hlt | rfl | hgt
    · exfalso
      have hmem : p2.1 + (k2 - k1) * d.1 = p1.1 ∧ p2.2 + (k2 - k1) * d.2 = p1.2 := by
        constructor <;> nlinarith
      have hnot := h2.2.2.2 (k2 - k1) ⟨by omega, by omega⟩
      rw [hmem.1, hmem.2] at hnot
      exact hnot h1.1
    · have hp1 : p1.1 = p2.1 := by linarith
      have hp2 : p1.2 = p2.2 := by linarith
      have hp : p1 = p2 := Prod.ext hp1 hp2
      subst hp
      rfl
    · exfalso
      have hmem : p1.1 + (k1 - k2) * d.1 = p2.1 ∧ p1.2 + (k1 - k2) * d.2 = p2.2 := by
        constructor <;> nlinarith
      have hnot := h1.2.2.2 (k1 - k2) ⟨by omega, by omega⟩
      rw [hmem.1, hmem.2] at hnot
      exact hnot h2.1
  · intro x hx
    simp only [Finset.mem_filter] at hx
    rcases hx with ⟨hxb, hxS, k0, hk0I, hk0S⟩
    let K := (Finset.Icc (1 : ℤ) n).filter (fun k => (x.1 - k * d.1, x.2 - k * d.2) ∈ S)
    have hKne : K.Nonempty := ⟨k0, Finset.mem_filter.mpr ⟨hk0I, hk0S⟩⟩
    let k := K.min' hKne
    have hkK : k ∈ K := Finset.min'_mem K hKne
    simp only [K, Finset.mem_filter, Finset.mem_Icc] at hkK
    refine ⟨⟨(x.1 - k * d.1, x.2 - k * d.2), k⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨hkK.2, hkK.1, ?_, ?_⟩
      · simpa [sub_add_cancel] using hxb
      · intro j ⟨hj1, hjk⟩ hmemS
        by_cases hjeq : j = k
        · subst hjeq
          have hxe : (x.1 - k * d.1 + k * d.1, x.2 - k * d.2 + k * d.2) = x := by
            ext <;> dsimp <;> ring
          rw [hxe] at hmemS
          exact hxS hmemS
        · have hkjK : k - j ∈ K := by
            simp only [K, Finset.mem_filter, Finset.mem_Icc]
            refine ⟨⟨by omega, by omega⟩, ?_⟩
            have h1 : x.1 - (k - j) * d.1 = x.1 - k * d.1 + j * d.1 := by ring
            have h2 : x.2 - (k - j) * d.2 = x.2 - k * d.2 + j * d.2 := by ring
            rw [h1, h2]
            exact hmemS
          have hle := Finset.min'_le K (k - j) hkjK
          omega
    · simp [sub_add_cancel]

lemma moves_eq_sum_reach (dirs : Finset (ℤ × ℤ)) (n : ℕ) (S : Finset (ℤ × ℤ)) :
    moves dirs n S = ∑ x ∈ board n, ∑ d ∈ dirs, if reach n S x d then 1 else 0 := by
  unfold moves
  rw [Finset.sum_comm]
  trans (∑ d ∈ dirs, ∑ x ∈ board n, if reach n S x d then 1 else 0)
  · refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [moves_dir_eq_card_reach n S d, Finset.card_filter]
  · exact Finset.sum_comm

/-- Prefix membership: `y` lies on the backward ray from `x` in direction `-d` within `n` steps. -/
def prefixMem (n : ℕ) (x d y : ℤ × ℤ) : Prop :=
  ∃ j ∈ Finset.Icc (0 : ℤ) n, y = (x.1 - j * d.1, x.2 - j * d.2)

noncomputable instance (n : ℕ) (x d y : ℤ × ℤ) : Decidable (prefixMem n x d y) := by
  unfold prefixMem
  infer_instance

/-- Section 2: Master weighted prefix-incidence inequality. -/
lemma weighted_prefix_bound (dirs : Finset (ℤ × ℤ)) (n D : ℕ)
    (w : (ℤ × ℤ) → (ℤ × ℤ) → ℕ)
    (hw : ∀ x ∈ board n, ∀ d ∈ dirs, w x d ≤ D)
    (S : Finset (ℤ × ℤ)) (hS : S ⊆ board n) :
    let load : (ℤ × ℤ) → ℕ := fun y =>
      ∑ x ∈ board n, ∑ d ∈ dirs, if prefixMem n x d y then w x d else 0
    (D : ℤ) * (moves dirs n S : ℤ) +
      (∑ x ∈ board n, ∑ d ∈ dirs, (w x d : ℤ)) +
      (∑ y ∈ S, ((D * dirs.card : ℤ) - (load y : ℤ))) ≤
      (D : ℤ) * ((dirs.card * (n * n) : ℕ) : ℤ) := by
  intro load
  have hpoint : ∀ x ∈ board n, ∀ d ∈ dirs,
      (D : ℤ) * ((if reach n S x d then (1 : ℤ) else 0) + (if x ∈ S then (1 : ℤ) else 0)) ≤
      ((D : ℤ) - (w x d : ℤ)) +
        (w x d : ℤ) * (∑ y ∈ S, if prefixMem n x d y then (1 : ℤ) else 0) := by
    intro x hx d hd
    have hwd : (w x d : ℤ) ≤ (D : ℤ) := by exact_mod_cast hw x hx d hd
    have hwd0 : (0 : ℤ) ≤ (w x d : ℤ) := Nat.cast_nonneg _
    have hr1 : (if reach n S x d then (1 : ℤ) else 0) + (if x ∈ S then (1 : ℤ) else 0) ≤ 1 := by
      by_cases hxS : x ∈ S
      · have hnr : ¬ reach n S x d := fun h => h.1 hxS
        simp [hxS, hnr]
      · split_ifs <;> omega
    have hr2 : (if reach n S x d then (1 : ℤ) else 0) + (if x ∈ S then (1 : ℤ) else 0) ≤
        ∑ y ∈ S, if prefixMem n x d y then (1 : ℤ) else 0 := by
      by_cases hxS : x ∈ S
      · have hnr : ¬ reach n S x d := fun h => h.1 hxS
        simp only [hxS, hnr, ↓reduceIte, zero_add]
        have hpx : prefixMem n x d x := ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.cast_nonneg n⟩, by simp⟩
        calc (1 : ℤ) = (if prefixMem n x d x then (1 : ℤ) else 0) := by simp [hpx]
          _ ≤ ∑ y ∈ S, if prefixMem n x d y then (1 : ℤ) else 0 := by
            refine Finset.single_le_sum (f := fun y => if prefixMem n x d y then (1 : ℤ) else 0)
              (fun y _ => ?_) hxS
            split_ifs <;> omega
      · simp only [hxS, ↓reduceIte, add_zero]
        by_cases hr : reach n S x d
        · simp only [hr, ↓reduceIte]
          rcases hr with ⟨_, k, hkI, hkS⟩
          have hpk : prefixMem n x d (x.1 - k * d.1, x.2 - k * d.2) :=
            ⟨k, Finset.mem_Icc.mpr ⟨by linarith [(Finset.mem_Icc.mp hkI).1], (Finset.mem_Icc.mp hkI).2⟩, rfl⟩
          calc (1 : ℤ) = (if prefixMem n x d (x.1 - k * d.1, x.2 - k * d.2) then (1 : ℤ) else 0) := by
                simp [hpk]
            _ ≤ ∑ y ∈ S, if prefixMem n x d y then (1 : ℤ) else 0 := by
              refine Finset.single_le_sum (f := fun y => if prefixMem n x d y then (1 : ℤ) else 0)
                (fun y _ => ?_) hkS
              split_ifs <;> omega
        · simp only [hr, ↓reduceIte]
          refine Finset.sum_nonneg (fun y _ => ?_)
          split_ifs <;> omega
    nlinarith
  have hsum :
      ∑ x ∈ board n, ∑ d ∈ dirs,
        (D : ℤ) * ((if reach n S x d then (1 : ℤ) else 0) + (if x ∈ S then (1 : ℤ) else 0)) ≤
      ∑ x ∈ board n, ∑ d ∈ dirs,
        (((D : ℤ) - (w x d : ℤ)) +
          (w x d : ℤ) * (∑ y ∈ S, if prefixMem n x d y then (1 : ℤ) else 0)) :=
    Finset.sum_le_sum (fun x hx => Finset.sum_le_sum (fun d hd => hpoint x hx d hd))
  have hlhs :
      ∑ x ∈ board n, ∑ d ∈ dirs,
        (D : ℤ) * ((if reach n S x d then (1 : ℤ) else 0) + (if x ∈ S then (1 : ℤ) else 0)) =
      (D : ℤ) * (moves dirs n S : ℤ) + (D : ℤ) * (dirs.card : ℤ) * (S.card : ℤ) := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : (∑ x ∈ board n, ∑ d ∈ dirs, if reach n S x d then (1 : ℤ) else 0) = (moves dirs n S : ℤ) := by
      rw [moves_eq_sum_reach]
      push_cast
      refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun d _ => ?_))
      split_ifs <;> simp
    have h2 : (∑ x ∈ board n, ∑ d ∈ dirs, if x ∈ S then (1 : ℤ) else 0) = (dirs.card : ℤ) * (S.card : ℤ) := by
      simp_rw [Finset.sum_const, nsmul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hf : (board n).filter (fun x => x ∈ S) = S := by
        ext x
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun hx => hS hx
      rw [hf]
      ring
    rw [h1, h2]
    ring
  have hrhs :
      ∑ x ∈ board n, ∑ d ∈ dirs,
        (((D : ℤ) - (w x d : ℤ)) +
          (w x d : ℤ) * (∑ y ∈ S, if prefixMem n x d y then (1 : ℤ) else 0)) =
      (D : ℤ) * ((dirs.card * (n * n) : ℕ) : ℤ) -
        (∑ x ∈ board n, ∑ d ∈ dirs, (w x d : ℤ)) +
        (∑ y ∈ S, (load y : ℤ)) := by
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hconst : ∑ x ∈ board n, ∑ d ∈ dirs, (D : ℤ) = (D : ℤ) * ((dirs.card * (n * n) : ℕ) : ℤ) := by
      simp [card_board]
      ring
    have hload :
        ∑ x ∈ board n, ∑ d ∈ dirs, (w x d : ℤ) * (∑ y ∈ S, if prefixMem n x d y then (1 : ℤ) else 0) =
        ∑ y ∈ S, (load y : ℤ) := by
      simp_rw [Finset.mul_sum, mul_ite, mul_one, mul_zero]
      trans (∑ x ∈ board n, ∑ y ∈ S, ∑ d ∈ dirs, if prefixMem n x d y then (w x d : ℤ) else 0)
      · refine Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        dsimp only [load]
        push_cast
        refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun d _ => ?_))
        split_ifs <;> simp
    rw [hconst, hload]
  have hSsum : ∑ y ∈ S, ((D * dirs.card : ℤ) - (load y : ℤ)) =
      (D : ℤ) * (dirs.card : ℤ) * (S.card : ℤ) - ∑ y ∈ S, (load y : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  linarith

/-- Corollary A: Unweighted (D = 1) prefix-incidence bound. -/
lemma unweighted_prefix_bound (dirs : Finset (ℤ × ℤ)) (n : ℕ)
    (P : (ℤ × ℤ) → (ℤ × ℤ) → Prop) [∀ x d, Decidable (P x d)]
    (hload : ∀ y ∈ board n,
      (∑ x ∈ board n, ∑ d ∈ dirs, if prefixMem n x d y ∧ P x d then (1 : ℕ) else 0) ≤ dirs.card)
    (S : Finset (ℤ × ℤ)) (hS : S ⊆ board n) :
    moves dirs n S + (∑ x ∈ board n, ∑ d ∈ dirs, if P x d then (1 : ℕ) else 0) ≤
      dirs.card * (n * n) := by
  let w : (ℤ × ℤ) → (ℤ × ℤ) → ℕ := fun x d => if P x d then 1 else 0
  have hw : ∀ x ∈ board n, ∀ d ∈ dirs, w x d ≤ 1 := by
    intro x _ d _
    dsimp only [w]
    split_ifs <;> omega
  have h := weighted_prefix_bound dirs n 1 w hw S hS
  dsimp only at h
  have hnonneg : (0 : ℤ) ≤ ∑ y ∈ S, (((1 : ℕ) : ℤ) * (dirs.card : ℤ) -
      ((∑ x ∈ board n, ∑ d ∈ dirs, if prefixMem n x d y then w x d else 0 : ℕ) : ℤ)) := by
    refine Finset.sum_nonneg (fun y hy => ?_)
    have hly : (∑ x ∈ board n, ∑ d ∈ dirs, if prefixMem n x d y then w x d else 0) ≤ dirs.card := by
      have heq : (∑ x ∈ board n, ∑ d ∈ dirs, if prefixMem n x d y then w x d else 0) =
          (∑ x ∈ board n, ∑ d ∈ dirs, if prefixMem n x d y ∧ P x d then 1 else 0) := by
        refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun d _ => ?_))
        dsimp only [w]
        by_cases h1 : prefixMem n x d y <;> by_cases h2 : P x d <;> simp [h1, h2]
      rw [heq]
      exact hload y (hS hy)
    have hlyz : ((∑ x ∈ board n, ∑ d ∈ dirs, if prefixMem n x d y then w x d else 0 : ℕ) : ℤ) ≤ dirs.card := by
      exact_mod_cast hly
    simp only [Nat.cast_one, one_mul]
    linarith
  have hcast : ((moves dirs n S + ∑ x ∈ board n, ∑ d ∈ dirs, w x d : ℕ) : ℤ) ≤
      ((dirs.card * (n * n) : ℕ) : ℤ) := by
    push_cast at h hnonneg ⊢
    linarith
  exact_mod_cast hcast

/-- Section 3: Base case n = 1 and general perimeter lower bound for n >= 2. -/
lemma moves_one (dirs : Finset (ℤ × ℤ)) (hdirs : ∀ d ∈ dirs, ValidDir d)
    (S : Finset (ℤ × ℤ)) (hS : S ⊆ board 1) : moves dirs 1 S = 0 := by
  rw [moves_eq_sum_reach]
  refine Finset.sum_eq_zero (fun x hx => Finset.sum_eq_zero (fun d hd => ?_))
  rw [if_neg]
  rintro ⟨hxS, k, hkI, hkS⟩
  have hx1 := (mem_board_iff 1 x).mp hx
  have hp1 := (mem_board_iff 1 _).mp (hS hkS)
  have hvd := hdirs d hd
  simp only [Finset.mem_Icc] at hkI
  have hx0 : x = (0, 0) := Prod.ext (by omega) (by omega)
  have hp0 : (x.1 - k * d.1, x.2 - k * d.2) = (0, 0) := Prod.ext (by omega) (by omega)
  have : (0, 0) ∈ S := hp0 ▸ hkS
  exact hxS (hx0 ▸ this)

lemma maxMoves_one (dirs : Finset (ℤ × ℤ)) (hdirs : ∀ d ∈ dirs, ValidDir d) :
    maxMoves dirs 1 = 0 := by
  unfold maxMoves
  apply Nat.eq_zero_of_le_zero
  refine Finset.sup_le (fun S hS => ?_)
  rw [moves_one dirs hdirs S (Finset.mem_powerset.mp hS)]

noncomputable def perim (n : ℕ) : Finset (ℤ × ℤ) :=
  (board n).filter (fun p => p.1 = 0 ∨ p.1 = (n : ℤ) - 1 ∨ p.2 = 0 ∨ p.2 = (n : ℤ) - 1)

noncomputable def interior (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Ico (1 : ℤ) ((n : ℤ) - 1)) ×ˢ (Finset.Ico (1 : ℤ) ((n : ℤ) - 1))

lemma perim_moves_ge (dirs : Finset (ℤ × ℤ)) (hdirs : ∀ d ∈ dirs, ValidDir d)
    (n : ℕ) (hn : 2 ≤ n) :
    dirs.card * ((n - 2) * (n - 2)) ≤ maxMoves dirs n := by
  have hsub : perim n ⊆ board n := Finset.filter_subset _ _
  have hle : moves dirs n (perim n) ≤ maxMoves dirs n :=
    Finset.le_sup (f := moves dirs n) (Finset.mem_powerset.mpr hsub)
  refine le_trans ?_ hle
  rw [moves_eq_sum_reach]
  have hint_sub : interior n ⊆ board n := by
    intro x hx
    simp only [interior, Finset.mem_product, Finset.mem_Ico] at hx
    rw [mem_board_iff]
    omega
  have hint_card : (interior n).card = (n - 2) * (n - 2) := by
    simp only [interior, Finset.card_product, Int.card_Ico]
    have h1 : (((n : ℤ) - 1 - 1).toNat) = n - 2 := by omega
    rw [h1]
  calc dirs.card * ((n - 2) * (n - 2))
      = ∑ x ∈ interior n, ∑ d ∈ dirs, (1 : ℕ) := by
        simp [hint_card, mul_comm]
    _ ≤ ∑ x ∈ interior n, ∑ d ∈ dirs, if reach n (perim n) x d then 1 else 0 := by
        refine Finset.sum_le_sum (fun x hx => Finset.sum_le_sum (fun d hd => ?_))
        have hreach : reach n (perim n) x d := by
          simp only [interior, Finset.mem_product, Finset.mem_Ico] at hx
          have hvd := hdirs d hd
          refine ⟨?_, ?_⟩
          · simp only [perim, Finset.mem_filter]
            intro h
            omega
          · let K := (Finset.Icc (0 : ℤ) n).filter (fun k => (x.1 - k * d.1, x.2 - k * d.2) ∈ board n)
            have h0K : (0 : ℤ) ∈ K := by
              simp only [K, Finset.mem_filter, Finset.mem_Icc, mem_board_iff]
              exact ⟨⟨le_rfl, Nat.cast_nonneg n⟩, by omega, by omega, by omega, by omega⟩
            have h1K : (1 : ℤ) ∈ K := by
              simp only [K, Finset.mem_filter, Finset.mem_Icc, mem_board_iff]
              rcases hvd with ⟨_, hd1l, hd1u, hd2l, hd2u⟩
              exact ⟨⟨by omega, by omega⟩, by omega, by omega, by omega, by omega⟩
            let k := K.max' ⟨0, h0K⟩
            have hkK : k ∈ K := Finset.max'_mem K ⟨0, h0K⟩
            have hk1 : 1 ≤ k := Finset.le_max' K 1 h1K
            simp only [K, Finset.mem_filter, Finset.mem_Icc] at hkK
            refine ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkK.1.2⟩, ?_⟩
            simp only [perim, Finset.mem_filter]
            refine ⟨hkK.2, ?_⟩
            have hkn : k < n := by
              have hb := (mem_board_iff n _).mp hkK.2
              rcases hvd with ⟨hdne, hd1l, hd1u, hd2l, hd2u⟩
              have h1 : d.1 = 1 ∨ d.1 = -1 ∨ d.2 = 1 ∨ d.2 = -1 := by
                by_contra h
                push Not at h
                have : d.1 = 0 := by omega
                have : d.2 = 0 := by omega
                exact hdne (Prod.ext ‹d.1 = 0› ‹d.2 = 0›)
              rcases h1 with h | h | h | h <;> nlinarith
            have hnext : (x.1 - (k + 1) * d.1, x.2 - (k + 1) * d.2) ∉ board n := by
              intro hmem
              have hk1K : k + 1 ∈ K := by
                simp only [K, Finset.mem_filter, Finset.mem_Icc]
                exact ⟨⟨by omega, by omega⟩, hmem⟩
              have := Finset.le_max' K (k + 1) hk1K
              omega
            have hb := (mem_board_iff n _).mp hkK.2
            rw [mem_board_iff] at hnext
            rcases hvd with ⟨_, hd1l, hd1u, hd2l, hd2u⟩
            have ha1 : x.1 - (k + 1) * d.1 = (x.1 - k * d.1) - d.1 := by ring
            have ha2 : x.2 - (k + 1) * d.2 = (x.2 - k * d.2) - d.2 := by ring
            rw [ha1, ha2] at hnext
            omega
        simp [hreach]
    _ ≤ ∑ x ∈ board n, ∑ d ∈ dirs, if reach n (perim n) x d then 1 else 0 := by
        exact Finset.sum_le_sum_of_subset hint_sub

-- Section 4: Uniform upper bounds for bishops (n >= 6) and queens (n >= 8)
-- (To be appended inside namespace A278212Proof)

def diagPred (L : ℕ → ℕ) (x : ℤ × ℤ) : Prop :=
  min x.1.toNat x.2.toNat < L (x.1 - x.2).natAbs

instance (L : ℕ → ℕ) (x : ℤ × ℤ) : Decidable (diagPred L x) := by
  unfold diagPred
  infer_instance

lemma sum_board_invol (n : ℕ) (T : ℤ × ℤ → ℤ × ℤ)
    (hmem : ∀ x ∈ board n, T x ∈ board n)
    (hinvol : ∀ x ∈ board n, T (T x) = x)
    (F : ℤ × ℤ → ℕ) :
    ∑ x ∈ board n, F (T x) = ∑ x ∈ board n, F x := by
  refine Finset.sum_bij (fun x _ => T x) hmem ?_ ?_ ?_
  · intro x1 hx1 x2 hx2 h
    have := congrArg T h
    rwa [hinvol x1 hx1, hinvol x2 hx2] at this
  · intro y hy
    exact ⟨T y, hmem y hy, hinvol y hy⟩
  · intro x _
    rfl

lemma diag_SE_load (n : ℕ) (L : ℕ → ℕ) (y : ℤ × ℤ) (hy : y ∈ board n) :
    (∑ x ∈ board n, if prefixMem n x (1, 1) y ∧ diagPred L x then (1 : ℕ) else 0) ≤
      L (y.1 - y.2).natAbs - min y.1.toNat y.2.toNat := by
  rw [← Finset.card_filter]
  have hyb := (mem_board_iff n y).mp hy
  calc ((board n).filter (fun x => prefixMem n x (1, 1) y ∧ diagPred L x)).card
      ≤ (Finset.range (L (y.1 - y.2).natAbs - min y.1.toNat y.2.toNat)).card := by
        refine Finset.card_le_card_of_injOn (fun x => (x.1 - y.1).toNat) ?_ ?_
        · intro x hx
          simp only [Finset.mem_coe, Finset.mem_filter] at hx
          rcases hx with ⟨hxb, ⟨j, hjI, hyeq⟩, hdp⟩
          simp only [Finset.mem_Icc] at hjI
          simp only [Finset.mem_coe, Finset.mem_range]
          have hx1 : x.1 = y.1 + j := by
            have := congrArg Prod.fst hyeq
            dsimp at this
            omega
          have hx2 : x.2 = y.2 + j := by
            have := congrArg Prod.snd hyeq
            dsimp at this
            omega
          have hdiff : x.1 - x.2 = y.1 - y.2 := by omega
          unfold diagPred at hdp
          rw [hdiff] at hdp
          omega
        · intro x1 hx1 x2 hx2 heq
          dsimp only at heq
          simp only [Finset.mem_coe, Finset.mem_filter] at hx1 hx2
          rcases hx1.2.1 with ⟨j1, hj1, hy1⟩
          rcases hx2.2.1 with ⟨j2, hj2, hy2⟩
          simp only [Finset.mem_Icc] at hj1 hj2
          have hx1a : x1.1 = y.1 + j1 := by have := congrArg Prod.fst hy1; dsimp at this; omega
          have hx1b : x1.2 = y.2 + j1 := by have := congrArg Prod.snd hy1; dsimp at this; omega
          have hx2a : x2.1 = y.1 + j2 := by have := congrArg Prod.fst hy2; dsimp at this; omega
          have hx2b : x2.2 = y.2 + j2 := by have := congrArg Prod.snd hy2; dsimp at this; omega
          have hj : j1 = j2 := by omega
          exact Prod.ext (by omega) (by omega)
    _ = L (y.1 - y.2).natAbs - min y.1.toNat y.2.toNat := Finset.card_range _

lemma diag_SE_count (n : ℕ) (hn : 1 ≤ n) (L : ℕ → ℕ)
    (hL : ∀ k < n, L k ≤ n - k) :
    L 0 + 2 * (∑ k ∈ Finset.Ico 1 n, L k) ≤
      ∑ x ∈ board n, if diagPred L x then (1 : ℕ) else 0 := by
  rw [← Finset.card_filter]
  let S := (board n).filter (diagPred L)
  let A0 : Finset (ℤ × ℤ) := (Finset.range (L 0)).image (fun t : ℕ => ((t : ℤ), (t : ℤ)))
  let idx := (Finset.Ico 1 n).sigma (fun k => Finset.range (L k))
  let A1 : Finset (ℤ × ℤ) := idx.image (fun kt => ((kt.2 : ℤ), ((kt.2 + kt.1 : ℕ) : ℤ)))
  let A2 : Finset (ℤ × ℤ) := idx.image (fun kt => (((kt.2 + kt.1 : ℕ) : ℤ), (kt.2 : ℤ)))
  have hA0_sub : A0 ⊆ S := by
    intro x hx
    simp only [A0, Finset.mem_image, Finset.mem_range] at hx
    rcases hx with ⟨t, ht, rfl⟩
    have hL0 := hL 0 (by omega)
    simp only [S, Finset.mem_filter, mem_board_iff, diagPred]
    refine ⟨⟨by omega, by omega, by omega, by omega⟩, ?_⟩
    simpa using ht
  have hA1_sub : A1 ⊆ S := by
    intro x hx
    simp only [A1, idx, Finset.mem_image, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at hx
    rcases hx with ⟨⟨k, t⟩, ⟨⟨hk1, hkn⟩, ht⟩, rfl⟩
    dsimp only at hk1 hkn ht ⊢
    have hLk := hL k hkn
    simp only [S, Finset.mem_filter, mem_board_iff, diagPred]
    refine ⟨⟨by omega, by omega, by omega, by omega⟩, ?_⟩
    have habs : ((t : ℤ) - ((t + k : ℕ) : ℤ)).natAbs = k := by omega
    have hmin : min ((t : ℤ).toNat) (((t + k : ℕ) : ℤ).toNat) = t := by omega
    rw [habs, hmin]
    exact ht
  have hA2_sub : A2 ⊆ S := by
    intro x hx
    simp only [A2, idx, Finset.mem_image, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at hx
    rcases hx with ⟨⟨k, t⟩, ⟨⟨hk1, hkn⟩, ht⟩, rfl⟩
    dsimp only at hk1 hkn ht ⊢
    have hLk := hL k hkn
    simp only [S, Finset.mem_filter, mem_board_iff, diagPred]
    refine ⟨⟨by omega, by omega, by omega, by omega⟩, ?_⟩
    have habs : (((t + k : ℕ) : ℤ) - (t : ℤ)).natAbs = k := by omega
    have hmin : min (((t + k : ℕ) : ℤ).toNat) ((t : ℤ).toNat) = t := by omega
    rw [habs, hmin]
    exact ht
  have hdisj01 : Disjoint A0 A1 := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    simp only [A0, Finset.mem_image, Finset.mem_range] at hx0
    simp only [A1, idx, Finset.mem_image, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at hx1
    rcases hx0 with ⟨t0, _, rfl⟩
    rcases hx1 with ⟨⟨k, t⟩, ⟨⟨hk1, _⟩, _⟩, heq⟩
    dsimp only at hk1 heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp at h1 h2
    omega
  have hdisj02 : Disjoint A0 A2 := by
    rw [Finset.disjoint_left]
    intro x hx0 hx2
    simp only [A0, Finset.mem_image, Finset.mem_range] at hx0
    simp only [A2, idx, Finset.mem_image, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at hx2
    rcases hx0 with ⟨t0, _, rfl⟩
    rcases hx2 with ⟨⟨k, t⟩, ⟨⟨hk1, _⟩, _⟩, heq⟩
    dsimp only at hk1 heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp at h1 h2
    omega
  have hdisj12 : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [A1, idx, Finset.mem_image, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at hx1
    simp only [A2, idx, Finset.mem_image, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at hx2
    rcases hx1 with ⟨⟨k1, t1⟩, ⟨⟨hk1, _⟩, _⟩, rfl⟩
    rcases hx2 with ⟨⟨k2, t2⟩, ⟨⟨hk2, _⟩, _⟩, heq⟩
    dsimp only at hk1 hk2 heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp at h1 h2
    omega
  have hcard0 : A0.card = L 0 := by
    rw [Finset.card_image_of_injective _ (fun a b h => by
      have := congrArg Prod.fst h; dsimp at this; omega)]
    exact Finset.card_range _
  have hcard_idx : idx.card = ∑ k ∈ Finset.Ico 1 n, L k := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl (fun k _ => Finset.card_range _)
  have hcard1 : A1.card = ∑ k ∈ Finset.Ico 1 n, L k := by
    rw [Finset.card_image_of_injective _ (fun ⟨k1, t1⟩ ⟨k2, t2⟩ h => by
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      dsimp at h1 h2
      have ht : t1 = t2 := by omega
      have hk : k1 = k2 := by omega
      subst ht; subst hk; rfl)]
    exact hcard_idx
  have hcard2 : A2.card = ∑ k ∈ Finset.Ico 1 n, L k := by
    rw [Finset.card_image_of_injective _ (fun ⟨k1, t1⟩ ⟨k2, t2⟩ h => by
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      dsimp at h1 h2
      have ht : t1 = t2 := by omega
      have hk : k1 = k2 := by omega
      subst ht; subst hk; rfl)]
    exact hcard_idx
  have hsub : (A0 ∪ A1) ∪ A2 ⊆ S :=
    Finset.union_subset (Finset.union_subset hA0_sub hA1_sub) hA2_sub
  have hcard_u : ((A0 ∪ A1) ∪ A2).card = L 0 + 2 * ∑ k ∈ Finset.Ico 1 n, L k := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj02, hdisj12⟩),
        Finset.card_union_of_disjoint hdisj01, hcard0, hcard1, hcard2]
    ring
  rw [← hcard_u]
  exact Finset.card_le_card hsub

def diagT (n : ℕ) (d x : ℤ × ℤ) : ℤ × ℤ :=
  if d = (1, 1) then (x.1, x.2)
  else if d = (-1, -1) then ((n : ℤ) - 1 - x.1, (n : ℤ) - 1 - x.2)
  else if d = (1, -1) then (x.1, (n : ℤ) - 1 - x.2)
  else ((n : ℤ) - 1 - x.1, x.2)

lemma diagT_mem (n : ℕ) (d : ℤ × ℤ) (x : ℤ × ℤ) (hx : x ∈ board n) :
    diagT n d x ∈ board n := by
  rw [mem_board_iff] at hx ⊢
  unfold diagT
  split_ifs <;> dsimp <;> omega

lemma diagT_invol (n : ℕ) (d x : ℤ × ℤ) : diagT n d (diagT n d x) = x := by
  unfold diagT
  split_ifs <;> ext <;> dsimp <;> omega

lemma diagT_prefixMem (n : ℕ) (d : ℤ × ℤ) (hd : d ∈ bishopDirs) (x y : ℤ × ℤ) :
    prefixMem n x d y ↔ prefixMem n (diagT n d x) (1, 1) (diagT n d y) := by
  rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
  simp only [bishopDirs, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · simp [diagT]
  · unfold prefixMem; simp only [diagT]; norm_num
    refine exists_congr (fun j => and_congr_right (fun _ =>
      ⟨fun ⟨h1, h2⟩ => ⟨by omega, by omega⟩, fun ⟨h1, h2⟩ => ⟨by omega, by omega⟩⟩))
  · unfold prefixMem; simp only [diagT]; norm_num
    refine exists_congr (fun j => and_congr_right (fun _ =>
      ⟨fun ⟨h1, h2⟩ => ⟨by omega, by omega⟩, fun ⟨h1, h2⟩ => ⟨by omega, by omega⟩⟩))
  · unfold prefixMem; simp only [diagT]; norm_num
    refine exists_congr (fun j => and_congr_right (fun _ =>
      ⟨fun ⟨h1, h2⟩ => ⟨by omega, by omega⟩, fun ⟨h1, h2⟩ => ⟨by omega, by omega⟩⟩))

lemma diag_dir_load (n : ℕ) (L : ℕ → ℕ) (d : ℤ × ℤ) (hd : d ∈ bishopDirs)
    (y : ℤ × ℤ) (hy : y ∈ board n) :
    (∑ x ∈ board n, if prefixMem n x d y ∧ diagPred L (diagT n d x) then (1 : ℕ) else 0) ≤
      L ((diagT n d y).1 - (diagT n d y).2).natAbs -
        min (diagT n d y).1.toNat (diagT n d y).2.toNat := by
  have heq :
      (∑ x ∈ board n, if prefixMem n x d y ∧ diagPred L (diagT n d x) then (1 : ℕ) else 0) =
      (∑ x ∈ board n, if prefixMem n x (1, 1) (diagT n d y) ∧ diagPred L x then (1 : ℕ) else 0) := by
    rw [← sum_board_invol n (diagT n d) (diagT_mem n d) (fun x _ => diagT_invol n d x)
          (fun x => if prefixMem n x (1, 1) (diagT n d y) ∧ diagPred L x then 1 else 0)]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    exact if_congr (and_congr_left' (diagT_prefixMem n d hd x y)) rfl rfl
  rw [heq]
  exact diag_SE_load n L (diagT n d y) (diagT_mem n d y hy)

lemma diag_dir_count (n : ℕ) (hn : 1 ≤ n) (L : ℕ → ℕ) (hL : ∀ k < n, L k ≤ n - k)
    (d : ℤ × ℤ) :
    L 0 + 2 * (∑ k ∈ Finset.Ico 1 n, L k) ≤
      ∑ x ∈ board n, if diagPred L (diagT n d x) then (1 : ℕ) else 0 := by
  rw [sum_board_invol n (diagT n d) (diagT_mem n d) (fun x _ => diagT_invol n d x)
        (fun x => if diagPred L x then 1 else 0)]
  exact diag_SE_count n hn L hL

-- Orthogonal uniform helpers
def orthDirs : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1)}

def orthPred (n : ℕ) (x : ℤ × ℤ) : Prop :=
  x.1.toNat < if x.2 = 0 ∨ x.2 = (n : ℤ) - 1 then 1 else 2

instance (n : ℕ) (x : ℤ × ℤ) : Decidable (orthPred n x) := by
  unfold orthPred
  infer_instance

def orthT (n : ℕ) (d x : ℤ × ℤ) : ℤ × ℤ :=
  if d = (1, 0) then (x.1, x.2)
  else if d = (-1, 0) then ((n : ℤ) - 1 - x.1, x.2)
  else if d = (0, 1) then (x.2, x.1)
  else ((n : ℤ) - 1 - x.2, (n : ℤ) - 1 - x.1)

lemma orthT_mem (n : ℕ) (d x : ℤ × ℤ) (hx : x ∈ board n) : orthT n d x ∈ board n := by
  rw [mem_board_iff] at hx ⊢
  unfold orthT
  split_ifs <;> dsimp <;> omega

lemma orthT_invol (n : ℕ) (d x : ℤ × ℤ) : orthT n d (orthT n d x) = x := by
  unfold orthT
  split_ifs <;> ext <;> dsimp <;> omega

lemma orthT_prefixMem (n : ℕ) (d : ℤ × ℤ) (hd : d ∈ orthDirs) (x y : ℤ × ℤ) :
    prefixMem n x d y ↔ prefixMem n (orthT n d x) (1, 0) (orthT n d y) := by
  rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
  simp only [orthDirs, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · simp [orthT]
  · unfold prefixMem; simp only [orthT]; norm_num
    refine exists_congr (fun j => and_congr_right (fun _ =>
      ⟨fun ⟨h1, h2⟩ => ⟨by omega, by omega⟩, fun ⟨h1, h2⟩ => ⟨by omega, by omega⟩⟩))
  · unfold prefixMem; simp only [orthT]; norm_num
    refine exists_congr (fun j => and_congr_right (fun _ =>
      ⟨fun ⟨h1, h2⟩ => ⟨by omega, by omega⟩, fun ⟨h1, h2⟩ => ⟨by omega, by omega⟩⟩))
  · unfold prefixMem; simp only [orthT]; norm_num
    refine exists_congr (fun j => and_congr_right (fun _ =>
      ⟨fun ⟨h1, h2⟩ => ⟨by omega, by omega⟩, fun ⟨h1, h2⟩ => ⟨by omega, by omega⟩⟩))

lemma orth_S_load (n : ℕ) (y : ℤ × ℤ) (hy : y ∈ board n) :
    (∑ x ∈ board n, if prefixMem n x (1, 0) y ∧ orthPred n x then (1 : ℕ) else 0) ≤
      (if y.2 = 0 ∨ y.2 = (n : ℤ) - 1 then 1 else 2) - y.1.toNat := by
  rw [← Finset.card_filter]
  have hyb := (mem_board_iff n y).mp hy
  calc ((board n).filter (fun x => prefixMem n x (1, 0) y ∧ orthPred n x)).card
      ≤ (Finset.range ((if y.2 = 0 ∨ y.2 = (n : ℤ) - 1 then 1 else 2) - y.1.toNat)).card := by
        refine Finset.card_le_card_of_injOn (fun x => (x.1 - y.1).toNat) ?_ ?_
        · intro x hx
          simp only [Finset.mem_coe, Finset.mem_filter] at hx
          rcases hx with ⟨_, ⟨j, hjI, hyeq⟩, hop⟩
          simp only [Finset.mem_Icc] at hjI
          simp only [Finset.mem_coe, Finset.mem_range]
          have hx1 : x.1 = y.1 + j := by have := congrArg Prod.fst hyeq; dsimp at this; omega
          have hx2 : x.2 = y.2 := by have := congrArg Prod.snd hyeq; dsimp at this; omega
          unfold orthPred at hop
          rw [hx2] at hop
          split_ifs at hop ⊢ <;> omega
        · intro x1 hx1 x2 hx2 heq
          dsimp only at heq
          simp only [Finset.mem_coe, Finset.mem_filter] at hx1 hx2
          rcases hx1.2.1 with ⟨j1, hj1, hy1⟩
          rcases hx2.2.1 with ⟨j2, hj2, hy2⟩
          simp only [Finset.mem_Icc] at hj1 hj2
          have hx1a : x1.1 = y.1 + j1 := by have := congrArg Prod.fst hy1; dsimp at this; omega
          have hx1b : x1.2 = y.2 := by have := congrArg Prod.snd hy1; dsimp at this; omega
          have hx2a : x2.1 = y.1 + j2 := by have := congrArg Prod.fst hy2; dsimp at this; omega
          have hx2b : x2.2 = y.2 := by have := congrArg Prod.snd hy2; dsimp at this; omega
          exact Prod.ext (by omega) (by omega)
    _ = (if y.2 = 0 ∨ y.2 = (n : ℤ) - 1 then 1 else 2) - y.1.toNat := Finset.card_range _

lemma orth_S_count (n : ℕ) (hn : 2 ≤ n) :
    2 * n - 2 ≤ ∑ x ∈ board n, if orthPred n x then (1 : ℕ) else 0 := by
  rw [← Finset.card_filter]
  let S := (board n).filter (orthPred n)
  let R0 : Finset (ℤ × ℤ) := (Finset.Ico (0 : ℤ) n).image (fun c => ((0 : ℤ), c))
  let R1 : Finset (ℤ × ℤ) := (Finset.Ico (1 : ℤ) ((n : ℤ) - 1)).image (fun c => ((1 : ℤ), c))
  have hR0 : R0 ⊆ S := by
    intro x hx
    simp only [R0, Finset.mem_image, Finset.mem_Ico] at hx
    rcases hx with ⟨c, ⟨hc0, hcn⟩, rfl⟩
    simp only [S, Finset.mem_filter, mem_board_iff, orthPred]
    refine ⟨⟨by omega, by omega, by omega, by omega⟩, ?_⟩
    split_ifs <;> omega
  have hR1 : R1 ⊆ S := by
    intro x hx
    simp only [R1, Finset.mem_image, Finset.mem_Ico] at hx
    rcases hx with ⟨c, ⟨hc1, hcn⟩, rfl⟩
    simp only [S, Finset.mem_filter, mem_board_iff, orthPred]
    refine ⟨⟨by omega, by omega, by omega, by omega⟩, ?_⟩
    split_ifs <;> omega
  have hdisj : Disjoint R0 R1 := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    simp only [R0, Finset.mem_image] at hx0
    simp only [R1, Finset.mem_image] at hx1
    rcases hx0 with ⟨c0, _, rfl⟩
    rcases hx1 with ⟨c1, _, heq⟩
    have := congrArg Prod.fst heq
    dsimp at this
    omega
  have hc0 : R0.card = n := by
    rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h), Int.card_Ico]
    omega
  have hc1 : R1.card = n - 2 := by
    rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h), Int.card_Ico]
    omega
  have hsub : R0 ∪ R1 ⊆ S := Finset.union_subset hR0 hR1
  have hcu : (R0 ∪ R1).card = 2 * n - 2 := by
    rw [Finset.card_union_of_disjoint hdisj, hc0, hc1]
    omega
  rw [← hcu]
  exact Finset.card_le_card hsub

lemma orth_dir_load (n : ℕ) (d : ℤ × ℤ) (hd : d ∈ orthDirs)
    (y : ℤ × ℤ) (hy : y ∈ board n) :
    (∑ x ∈ board n, if prefixMem n x d y ∧ orthPred n (orthT n d x) then (1 : ℕ) else 0) ≤
      (if (orthT n d y).2 = 0 ∨ (orthT n d y).2 = (n : ℤ) - 1 then 1 else 2) - (orthT n d y).1.toNat := by
  have heq :
      (∑ x ∈ board n, if prefixMem n x d y ∧ orthPred n (orthT n d x) then (1 : ℕ) else 0) =
      (∑ x ∈ board n, if prefixMem n x (1, 0) (orthT n d y) ∧ orthPred n x then (1 : ℕ) else 0) := by
    rw [← sum_board_invol n (orthT n d) (orthT_mem n d) (fun x _ => orthT_invol n d x)
          (fun x => if prefixMem n x (1, 0) (orthT n d y) ∧ orthPred n x then 1 else 0)]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    exact if_congr (and_congr_left' (orthT_prefixMem n d hd x y)) rfl rfl
  rw [heq]
  exact orth_S_load n (orthT n d y) (orthT_mem n d y hy)

lemma orth_dir_count (n : ℕ) (hn : 2 ≤ n) (d : ℤ × ℤ) :
    2 * n - 2 ≤ ∑ x ∈ board n, if orthPred n (orthT n d x) then (1 : ℕ) else 0 := by
  rw [sum_board_invol n (orthT n d) (orthT_mem n d) (fun x _ => orthT_invol n d x)
        (fun x => if orthPred n x then 1 else 0)]
  exact orth_S_count n hn

-- Uniform Bishops (n >= 6)
def L_B (n k : ℕ) : ℕ :=
  if k = 1 then 3 else if n - 2 ≤ k then 1 else 2

lemma L_B_le (n : ℕ) (hn : 6 ≤ n) (k : ℕ) (hk : k < n) : L_B n k ≤ n - k := by
  unfold L_B
  split_ifs <;> omega

lemma L_B_sum (n : ℕ) (hn : 6 ≤ n) :
    L_B n 0 + 2 * (∑ k ∈ Finset.Ico 1 n, L_B n k) = 4 * n - 4 := by
  have h1 : ∑ k ∈ Finset.Ico 1 n, L_B n k = L_B n 1 + ∑ k ∈ Finset.Ico 2 n, L_B n k :=
    Finset.sum_eq_sum_Ico_succ_bot (by omega) (L_B n)
  have h2 : ∑ k ∈ Finset.Ico 2 n, L_B n k =
      (∑ k ∈ Finset.Ico 2 (n - 1), L_B n k) + L_B n (n - 1) := by
    have heq : n = (n - 1) + 1 := by omega
    conv_lhs => rw [heq]
    exact Finset.sum_Ico_succ_top (by omega) (L_B n)
  have h3 : ∑ k ∈ Finset.Ico 2 (n - 1), L_B n k =
      (∑ k ∈ Finset.Ico 2 (n - 2), L_B n k) + L_B n (n - 2) := by
    have heq : n - 1 = (n - 2) + 1 := by omega
    conv_lhs => rw [heq]
    exact Finset.sum_Ico_succ_top (by omega) (L_B n)
  have hmid : ∑ k ∈ Finset.Ico 2 (n - 2), L_B n k = 2 * (n - 4) := by
    have hcongr : ∑ k ∈ Finset.Ico 2 (n - 2), L_B n k = ∑ _k ∈ Finset.Ico 2 (n - 2), 2 := by
      refine Finset.sum_congr rfl (fun k hk => ?_)
      simp only [Finset.mem_Ico] at hk
      rw [L_B, if_neg (by omega), if_neg (by omega)]
    rw [hcongr, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    omega
  have h0 : L_B n 0 = 2 := by rw [L_B, if_neg (by omega), if_neg (by omega)]
  have ha : L_B n 1 = 3 := by rw [L_B, if_pos rfl]
  have hb : L_B n (n - 2) = 1 := by rw [L_B, if_neg (by omega), if_pos (by omega)]
  have hc : L_B n (n - 1) = 1 := by rw [L_B, if_neg (by omega), if_pos (by omega)]
  rw [h1, h2, h3, hmid, h0, ha, hb, hc]
  omega

lemma bishop_load_ordered (n a b c d : ℕ) (hn : 6 ≤ n)
    (hab : a + b = n - 1) (hcd : c + d = n - 1)
    (h1 : a ≤ c) (h2 : c ≤ d) :
    (L_B n (c - a) - a) + (L_B n (c - a) - d) +
    (L_B n (d - a) - a) + (L_B n (d - a) - c) ≤ 4 := by
  generalize hv1 : L_B n (c - a) = v1
  generalize hv2 : L_B n (d - a) = v2
  unfold L_B at hv1 hv2
  split_ifs at hv1 <;> split_ifs at hv2 <;> omega

lemma bishop_load_sym1 (n a b c d : ℕ) (hn : 6 ≤ n)
    (hab : a + b = n - 1) (hcd : c + d = n - 1)
    (hle1 : a ≤ b) (hle2 : c ≤ d) :
    (L_B n ((a : ℤ) - (c : ℤ)).natAbs - min a c) +
    (L_B n ((b : ℤ) - (d : ℤ)).natAbs - min b d) +
    (L_B n ((a : ℤ) - (d : ℤ)).natAbs - min a d) +
    (L_B n ((b : ℤ) - (c : ℤ)).natAbs - min b c) ≤ 4 := by
  rcases le_total a c with hac | hca
  · have h := bishop_load_ordered n a b c d hn hab hcd hac hle2
    have e1 : ((a : ℤ) - (c : ℤ)).natAbs = c - a := by omega
    have e2 : ((b : ℤ) - (d : ℤ)).natAbs = c - a := by omega
    have e3 : ((a : ℤ) - (d : ℤ)).natAbs = d - a := by omega
    have e4 : ((b : ℤ) - (c : ℤ)).natAbs = d - a := by omega
    rw [e1, e2, e3, e4, Nat.min_eq_left hac, Nat.min_eq_right (by omega : d ≤ b),
        Nat.min_eq_left (by omega : a ≤ d), Nat.min_eq_right (by omega : c ≤ b)]
    exact h
  · have h := bishop_load_ordered n c d a b hn hcd hab hca hle1
    have e1 : ((a : ℤ) - (c : ℤ)).natAbs = a - c := by omega
    have e2 : ((b : ℤ) - (d : ℤ)).natAbs = a - c := by omega
    have e3 : ((a : ℤ) - (d : ℤ)).natAbs = b - c := by omega
    have e4 : ((b : ℤ) - (c : ℤ)).natAbs = b - c := by omega
    rw [e1, e2, e3, e4, Nat.min_eq_right hca, Nat.min_eq_left (by omega : b ≤ d),
        Nat.min_eq_left (by omega : a ≤ d), Nat.min_eq_right (by omega : c ≤ b)]
    omega

lemma bishop_load_arith (n a b c d : ℕ) (hn : 6 ≤ n)
    (hab : a + b = n - 1) (hcd : c + d = n - 1) :
    (L_B n ((a : ℤ) - (c : ℤ)).natAbs - min a c) +
    (L_B n ((b : ℤ) - (d : ℤ)).natAbs - min b d) +
    (L_B n ((a : ℤ) - (d : ℤ)).natAbs - min a d) +
    (L_B n ((b : ℤ) - (c : ℤ)).natAbs - min b c) ≤ 4 := by
  rcases le_total a b with hab' | hba'
  · rcases le_total c d with hcd' | hdc'
    · exact bishop_load_sym1 n a b c d hn hab hcd hab' hcd'
    · have h := bishop_load_sym1 n a b d c hn hab (by omega) hab' hdc'
      omega
  · rcases le_total c d with hcd' | hdc'
    · have h := bishop_load_sym1 n b a c d hn (by omega) hcd hba' hcd'
      omega
    · have h := bishop_load_sym1 n b a d c hn (by omega) (by omega) hba' hdc'
      omega

lemma bishop_upper_ge6 (n : ℕ) (hn : 6 ≤ n) : a n ≤ 4 * ((n - 2) * (n - 2)) := by
  unfold a maxMoves
  refine Finset.sup_le (fun S hS => ?_)
  have hSsub : S ⊆ board n := Finset.mem_powerset.mp hS
  let P : (ℤ × ℤ) → (ℤ × ℤ) → Prop := fun x d => diagPred (L_B n) (diagT n d x)
  have hload : ∀ y ∈ board n,
      (∑ x ∈ board n, ∑ d ∈ bishopDirs, if prefixMem n x d y ∧ P x d then (1 : ℕ) else 0) ≤
        bishopDirs.card := by
    intro y hy
    rw [Finset.sum_comm, bishopDirs_card]
    have hdir_sum :
        (∑ d ∈ bishopDirs, ∑ x ∈ board n, if prefixMem n x d y ∧ P x d then (1 : ℕ) else 0) ≤
        ∑ d ∈ bishopDirs,
          (L_B n ((diagT n d y).1 - (diagT n d y).2).natAbs -
            min (diagT n d y).1.toNat (diagT n d y).2.toNat) :=
      Finset.sum_le_sum (fun d hd => diag_dir_load n (L_B n) d hd y hy)
    refine le_trans hdir_sum ?_
    have hyb := (mem_board_iff n y).mp hy
    let aa := y.1.toNat
    let bb := ((n : ℤ) - 1 - y.1).toNat
    let cc := y.2.toNat
    let dd := ((n : ℤ) - 1 - y.2).toNat
    have haa : (aa : ℤ) = y.1 := by omega
    have hbb : (bb : ℤ) = (n : ℤ) - 1 - y.1 := by omega
    have hcc : (cc : ℤ) = y.2 := by omega
    have hdd : (dd : ℤ) = (n : ℤ) - 1 - y.2 := by omega
    have h4 : ∑ d ∈ bishopDirs,
          (L_B n ((diagT n d y).1 - (diagT n d y).2).natAbs -
            min (diagT n d y).1.toNat (diagT n d y).2.toNat) =
        (L_B n ((aa : ℤ) - (cc : ℤ)).natAbs - min aa cc) +
        (L_B n ((aa : ℤ) - (dd : ℤ)).natAbs - min aa dd) +
        (L_B n ((bb : ℤ) - (cc : ℤ)).natAbs - min bb cc) +
        (L_B n ((bb : ℤ) - (dd : ℤ)).natAbs - min bb dd) := by
      have hm1 : ((1 : ℤ), (1 : ℤ)) ∉ ({((1 : ℤ), (-1 : ℤ)), ((-1 : ℤ), (1 : ℤ)), ((-1 : ℤ), (-1 : ℤ))} : Finset (ℤ × ℤ)) := by decide
      have hm2 : ((1 : ℤ), (-1 : ℤ)) ∉ ({((-1 : ℤ), (1 : ℤ)), ((-1 : ℤ), (-1 : ℤ))} : Finset (ℤ × ℤ)) := by decide
      have hm3 : ((-1 : ℤ), (1 : ℤ)) ∉ ({((-1 : ℤ), (-1 : ℤ))} : Finset (ℤ × ℤ)) := by decide
      unfold bishopDirs
      rw [Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_insert hm3, Finset.sum_singleton]
      have t1 : diagT n (1, 1) y = (y.1, y.2) := by simp [diagT]
      have t2 : diagT n (1, -1) y = (y.1, (n : ℤ) - 1 - y.2) := by simp [diagT]
      have t3 : diagT n (-1, 1) y = ((n : ℤ) - 1 - y.1, y.2) := by simp [diagT]
      have t4 : diagT n (-1, -1) y = ((n : ℤ) - 1 - y.1, (n : ℤ) - 1 - y.2) := by simp [diagT]
      rw [t1, t2, t3, t4]
      dsimp only
      rw [← hbb, ← hdd, ← haa, ← hcc]
      simp only [Int.toNat_natCast]
      omega
    rw [h4]
    have harith := bishop_load_arith n aa bb cc dd hn (by omega) (by omega)
    omega
  have hbound := unweighted_prefix_bound bishopDirs n P hload S hSsub
  have hcnt : 16 * (n - 1) ≤ ∑ x ∈ board n, ∑ d ∈ bishopDirs, if P x d then (1 : ℕ) else 0 := by
    rw [Finset.sum_comm]
    have h1 : ∀ d ∈ bishopDirs,
        4 * n - 4 ≤ ∑ x ∈ board n, if P x d then (1 : ℕ) else 0 := by
      intro d _
      rw [← L_B_sum n hn]
      exact diag_dir_count n (by omega) (L_B n) (L_B_le n hn) d
    calc 16 * (n - 1)
        = ∑ _d ∈ bishopDirs, (4 * n - 4) := by
          rw [Finset.sum_const, bishopDirs_card, smul_eq_mul]
          omega
      _ ≤ ∑ d ∈ bishopDirs, ∑ x ∈ board n, if P x d then (1 : ℕ) else 0 :=
          Finset.sum_le_sum h1
  rw [bishopDirs_card] at hbound
  have hsq : 4 * (n * n) - 16 * (n - 1) = 4 * ((n - 2) * (n - 2)) := by
    zify [show 2 ≤ n by omega, show 1 ≤ n by omega,
          show 16 * (n - 1) ≤ 4 * (n * n) by nlinarith]
    ring
  omega

-- Uniform Queens (n >= 8)
def L_Q (n k : ℕ) : ℕ :=
  if k = 0 then 4
  else if k = 1 then 5
  else if k = 2 then 4
  else if k ≤ n - 4 then 3
  else if k = n - 3 then 2
  else 1

lemma L_Q_le (n : ℕ) (hn : 8 ≤ n) (k : ℕ) (hk : k < n) : L_Q n k ≤ n - k := by
  unfold L_Q
  split_ifs <;> omega

lemma L_Q_sum (n : ℕ) (hn : 8 ≤ n) :
    L_Q n 0 + 2 * (∑ k ∈ Finset.Ico 1 n, L_Q n k) = 6 * n - 6 := by
  have h1 : ∑ k ∈ Finset.Ico 1 n, L_Q n k = L_Q n 1 + ∑ k ∈ Finset.Ico 2 n, L_Q n k :=
    Finset.sum_eq_sum_Ico_succ_bot (by omega) (L_Q n)
  have h2 : ∑ k ∈ Finset.Ico 2 n, L_Q n k = L_Q n 2 + ∑ k ∈ Finset.Ico 3 n, L_Q n k :=
    Finset.sum_eq_sum_Ico_succ_bot (by omega) (L_Q n)
  have h3 : ∑ k ∈ Finset.Ico 3 n, L_Q n k =
      (∑ k ∈ Finset.Ico 3 (n - 1), L_Q n k) + L_Q n (n - 1) := by
    have heq : n = (n - 1) + 1 := by omega
    conv_lhs => rw [heq]
    exact Finset.sum_Ico_succ_top (by omega) (L_Q n)
  have h4 : ∑ k ∈ Finset.Ico 3 (n - 1), L_Q n k =
      (∑ k ∈ Finset.Ico 3 (n - 2), L_Q n k) + L_Q n (n - 2) := by
    have heq : n - 1 = (n - 2) + 1 := by omega
    conv_lhs => rw [heq]
    exact Finset.sum_Ico_succ_top (by omega) (L_Q n)
  have h5 : ∑ k ∈ Finset.Ico 3 (n - 2), L_Q n k =
      (∑ k ∈ Finset.Ico 3 (n - 3), L_Q n k) + L_Q n (n - 3) := by
    have heq : n - 2 = (n - 3) + 1 := by omega
    conv_lhs => rw [heq]
    exact Finset.sum_Ico_succ_top (by omega) (L_Q n)
  have hmid : ∑ k ∈ Finset.Ico 3 (n - 3), L_Q n k = 3 * (n - 6) := by
    have hcongr : ∑ k ∈ Finset.Ico 3 (n - 3), L_Q n k = ∑ _k ∈ Finset.Ico 3 (n - 3), 3 := by
      refine Finset.sum_congr rfl (fun k hk => ?_)
      simp only [Finset.mem_Ico] at hk
      rw [L_Q, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    rw [hcongr, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    omega
  have v0 : L_Q n 0 = 4 := by rw [L_Q, if_pos rfl]
  have v1 : L_Q n 1 = 5 := by rw [L_Q, if_neg (by omega), if_pos rfl]
  have v2 : L_Q n 2 = 4 := by rw [L_Q, if_neg (by omega), if_neg (by omega), if_pos rfl]
  have v3 : L_Q n (n - 3) = 2 := by
    rw [L_Q, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
  have v4 : L_Q n (n - 2) = 1 := by
    rw [L_Q, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have v5 : L_Q n (n - 1) = 1 := by
    rw [L_Q, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  rw [h1, h2, h3, h4, h5, hmid, v0, v1, v2, v3, v4, v5]
  omega

lemma queen_load_ordered (n a b c d : ℕ) (hn : 8 ≤ n)
    (hab : a + b = n - 1) (hcd : c + d = n - 1)
    (h1 : a ≤ c) (h2 : c ≤ d) :
    ((if c = 0 ∨ d = 0 then 1 else 2) - a) +
    ((if c = 0 ∨ d = 0 then 1 else 2) - b) +
    ((if a = 0 ∨ b = 0 then 1 else 2) - c) +
    ((if a = 0 ∨ b = 0 then 1 else 2) - d) +
    (L_Q n (c - a) - a) + (L_Q n (c - a) - d) +
    (L_Q n (d - a) - a) + (L_Q n (d - a) - c) ≤ 8 := by
  have hd4 : 4 ≤ d := by omega
  have hb4 : 4 ≤ b := by omega
  have hob : (if c = 0 ∨ d = 0 then 1 else 2) - b = 0 := by split_ifs <;> omega
  have hod : (if a = 0 ∨ b = 0 then 1 else 2) - d = 0 := by split_ifs <;> omega
  rw [hob, hod]
  have hle5 : ∀ k, L_Q n k ≤ 5 := fun k => by unfold L_Q; split_ifs <;> omega
  have h1le5 := hle5 (c - a)
  have h2le5 := hle5 (d - a)
  by_cases ha3 : 3 ≤ a
  · have ho1 : (if c = 0 ∨ d = 0 then 1 else 2) - a = 0 := by split_ifs <;> omega
    have ho2 : (if a = 0 ∨ b = 0 then 1 else 2) - c = 0 := by split_ifs <;> omega
    rw [ho1, ho2]
    omega
  by_cases ha0 : a = 0
  · subst ha0
    have ho2 : (if (0 : ℕ) = 0 ∨ b = 0 then 1 else 2) = 1 := if_pos (Or.inl rfl)
    rw [ho2]
    by_cases hc0 : c = 0
    · subst hc0
      have ho1 : (if (0 : ℕ) = 0 ∨ d = 0 then 1 else 2) = 1 := if_pos (Or.inl rfl)
      have v1 : L_Q n (0 - 0) = 4 := by rw [L_Q, if_pos rfl]
      have v2 : L_Q n (d - 0) = 1 := by
        rw [L_Q, if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega)]
      rw [ho1, v1, v2]; omega
    have ho1 : (if c = 0 ∨ d = 0 then 1 else 2) = 2 := if_neg (by omega)
    rw [ho1]
    by_cases hc1 : c = 1
    · subst hc1
      have v1 : L_Q n (1 - 0) = 5 := by rw [L_Q, if_neg (by omega), if_pos rfl]
      have v2 : L_Q n (d - 0) = 1 := by
        rw [L_Q, if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega)]
      rw [v1, v2]; omega
    by_cases hc2 : c = 2
    · subst hc2
      have v1 : L_Q n (2 - 0) = 4 := by
        rw [L_Q, if_neg (by omega), if_neg (by omega), if_pos rfl]
      have v2 : L_Q n (d - 0) = 2 := by
        rw [L_Q, if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_pos (by omega)]
      rw [v1, v2]; omega
    have v1 : L_Q n (c - 0) = 3 := by
      rw [L_Q, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have v2 : L_Q n (d - 0) = 3 := by
      rw [L_Q, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    rw [v1, v2]; omega
  by_cases ha1 : a = 1
  · subst ha1
    have ho1 : (if c = 0 ∨ d = 0 then 1 else 2) = 2 := if_neg (by omega)
    have ho2 : (if (1 : ℕ) = 0 ∨ b = 0 then 1 else 2) = 2 := if_neg (by omega)
    rw [ho1, ho2]
    by_cases hc1 : c = 1
    · subst hc1
      have v1 : L_Q n (1 - 1) = 4 := by rw [L_Q, if_pos rfl]
      have v2 : L_Q n (d - 1) = 2 := by
        rw [L_Q, if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_pos (by omega)]
      rw [v1, v2]; omega
    by_cases hc2 : c = 2
    · subst hc2
      have v1 : L_Q n (2 - 1) = 5 := by rw [L_Q, if_neg (by omega), if_pos rfl]
      have v2 : L_Q n (d - 1) = 3 := by
        rw [L_Q, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      rw [v1, v2]; omega
    have v1_le : L_Q n (c - 1) ≤ 4 := by unfold L_Q; split_ifs <;> omega
    have v2_le : L_Q n (d - 1) ≤ 4 := by unfold L_Q; split_ifs <;> omega
    omega
  have ha2 : a = 2 := by omega
  subst ha2
  have ho1 : (if c = 0 ∨ d = 0 then 1 else 2) - 2 = 0 := by split_ifs <;> omega
  have ho2 : (if (2 : ℕ) = 0 ∨ b = 0 then 1 else 2) - c = 0 := by split_ifs <;> omega
  rw [ho1, ho2]
  by_cases hc2 : c = 2
  · subst hc2
    have v1 : L_Q n (2 - 2) = 4 := by rw [L_Q, if_pos rfl]
    rw [v1]; omega
  by_cases hd5 : 5 ≤ d
  · omega
  have hd_eq : d = 4 := by omega
  have v2 : L_Q n (d - 2) = 4 := by
    rw [hd_eq]; rw [L_Q, if_neg (by omega), if_neg (by omega), if_pos rfl]
  rw [v2]; omega

lemma queen_load_sym1 (n a b c d : ℕ) (hn : 8 ≤ n)
    (hab : a + b = n - 1) (hcd : c + d = n - 1)
    (hle1 : a ≤ b) (hle2 : c ≤ d) :
    ((if c = 0 ∨ d = 0 then 1 else 2) - a) +
    ((if c = 0 ∨ d = 0 then 1 else 2) - b) +
    ((if a = 0 ∨ b = 0 then 1 else 2) - c) +
    ((if a = 0 ∨ b = 0 then 1 else 2) - d) +
    (L_Q n ((a : ℤ) - (c : ℤ)).natAbs - min a c) +
    (L_Q n ((b : ℤ) - (d : ℤ)).natAbs - min b d) +
    (L_Q n ((a : ℤ) - (d : ℤ)).natAbs - min a d) +
    (L_Q n ((b : ℤ) - (c : ℤ)).natAbs - min b c) ≤ 8 := by
  rcases le_total a c with hac | hca
  · have h := queen_load_ordered n a b c d hn hab hcd hac hle2
    have e1 : ((a : ℤ) - (c : ℤ)).natAbs = c - a := by omega
    have e2 : ((b : ℤ) - (d : ℤ)).natAbs = c - a := by omega
    have e3 : ((a : ℤ) - (d : ℤ)).natAbs = d - a := by omega
    have e4 : ((b : ℤ) - (c : ℤ)).natAbs = d - a := by omega
    rw [e1, e2, e3, e4, Nat.min_eq_left hac, Nat.min_eq_right (by omega : d ≤ b),
        Nat.min_eq_left (by omega : a ≤ d), Nat.min_eq_right (by omega : c ≤ b)]
    exact h
  · have h := queen_load_ordered n c d a b hn hcd hab hca hle1
    have e1 : ((a : ℤ) - (c : ℤ)).natAbs = a - c := by omega
    have e2 : ((b : ℤ) - (d : ℤ)).natAbs = a - c := by omega
    have e3 : ((a : ℤ) - (d : ℤ)).natAbs = b - c := by omega
    have e4 : ((b : ℤ) - (c : ℤ)).natAbs = b - c := by omega
    rw [e1, e2, e3, e4, Nat.min_eq_right hca, Nat.min_eq_left (by omega : b ≤ d),
        Nat.min_eq_left (by omega : a ≤ d), Nat.min_eq_right (by omega : c ≤ b)]
    omega

lemma queen_load_arith (n a b c d : ℕ) (hn : 8 ≤ n)
    (hab : a + b = n - 1) (hcd : c + d = n - 1) :
    ((if c = 0 ∨ d = 0 then 1 else 2) - a) +
    ((if c = 0 ∨ d = 0 then 1 else 2) - b) +
    ((if a = 0 ∨ b = 0 then 1 else 2) - c) +
    ((if a = 0 ∨ b = 0 then 1 else 2) - d) +
    (L_Q n ((a : ℤ) - (c : ℤ)).natAbs - min a c) +
    (L_Q n ((b : ℤ) - (d : ℤ)).natAbs - min b d) +
    (L_Q n ((a : ℤ) - (d : ℤ)).natAbs - min a d) +
    (L_Q n ((b : ℤ) - (c : ℤ)).natAbs - min b c) ≤ 8 := by
  have eo1 : (if b = 0 ∨ a = 0 then (1 : ℕ) else 2) = (if a = 0 ∨ b = 0 then 1 else 2) :=
    if_congr or_comm rfl rfl
  have eo2 : (if d = 0 ∨ c = 0 then (1 : ℕ) else 2) = (if c = 0 ∨ d = 0 then 1 else 2) :=
    if_congr or_comm rfl rfl
  rcases le_total a b with hab' | hba'
  · rcases le_total c d with hcd' | hdc'
    · exact queen_load_sym1 n a b c d hn hab hcd hab' hcd'
    · have h := queen_load_sym1 n a b d c hn hab (by omega) hab' hdc'
      rw [eo2] at h
      omega
  · rcases le_total c d with hcd' | hdc'
    · have h := queen_load_sym1 n b a c d hn (by omega) hcd hba' hcd'
      rw [eo1] at h
      omega
    · have h := queen_load_sym1 n b a d c hn (by omega) (by omega) hba' hdc'
      rw [eo1, eo2] at h
      omega

lemma queenDirs_eq_union : queenDirs = bishopDirs ∪ orthDirs := by decide
lemma bishopDirs_disjoint_orthDirs : Disjoint bishopDirs orthDirs := by decide

lemma queen_upper_ge8 (n : ℕ) (hn : 8 ≤ n) : q n ≤ 8 * ((n - 2) * (n - 2)) := by
  unfold q maxMoves
  refine Finset.sup_le (fun S hS => ?_)
  have hSsub : S ⊆ board n := Finset.mem_powerset.mp hS
  let P : (ℤ × ℤ) → (ℤ × ℤ) → Prop := fun x d =>
    if d ∈ bishopDirs then diagPred (L_Q n) (diagT n d x)
    else orthPred n (orthT n d x)
  have hload : ∀ y ∈ board n,
      (∑ x ∈ board n, ∑ d ∈ queenDirs, if prefixMem n x d y ∧ P x d then (1 : ℕ) else 0) ≤
        queenDirs.card := by
    intro y hy
    rw [Finset.sum_comm, queenDirs_card, queenDirs_eq_union,
        Finset.sum_union bishopDirs_disjoint_orthDirs]
    have hbd :
        (∑ d ∈ bishopDirs, ∑ x ∈ board n, if prefixMem n x d y ∧ P x d then (1 : ℕ) else 0) ≤
        ∑ d ∈ bishopDirs,
          (L_Q n ((diagT n d y).1 - (diagT n d y).2).natAbs -
            min (diagT n d y).1.toNat (diagT n d y).2.toNat) := by
      refine Finset.sum_le_sum (fun d hd => ?_)
      have hcongr :
          (∑ x ∈ board n, if prefixMem n x d y ∧ P x d then (1 : ℕ) else 0) =
          (∑ x ∈ board n, if prefixMem n x d y ∧ diagPred (L_Q n) (diagT n d x) then (1 : ℕ) else 0) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        simp only [P, hd, ↓reduceIte]
      rw [hcongr]
      exact diag_dir_load n (L_Q n) d hd y hy
    have hod :
        (∑ d ∈ orthDirs, ∑ x ∈ board n, if prefixMem n x d y ∧ P x d then (1 : ℕ) else 0) ≤
        ∑ d ∈ orthDirs,
          ((if (orthT n d y).2 = 0 ∨ (orthT n d y).2 = (n : ℤ) - 1 then 1 else 2) -
            (orthT n d y).1.toNat) := by
      refine Finset.sum_le_sum (fun d hd => ?_)
      have hnot : d ∉ bishopDirs := Finset.disjoint_right.mp bishopDirs_disjoint_orthDirs hd
      have hcongr :
          (∑ x ∈ board n, if prefixMem n x d y ∧ P x d then (1 : ℕ) else 0) =
          (∑ x ∈ board n, if prefixMem n x d y ∧ orthPred n (orthT n d x) then (1 : ℕ) else 0) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        simp only [P, hnot, ↓reduceIte]
      rw [hcongr]
      exact orth_dir_load n d hd y hy
    refine le_trans (Nat.add_le_add hbd hod) ?_
    have hyb := (mem_board_iff n y).mp hy
    let aa := y.1.toNat
    let bb := ((n : ℤ) - 1 - y.1).toNat
    let cc := y.2.toNat
    let dd := ((n : ℤ) - 1 - y.2).toNat
    have haa : (aa : ℤ) = y.1 := by omega
    have hbb : (bb : ℤ) = (n : ℤ) - 1 - y.1 := by omega
    have hcc : (cc : ℤ) = y.2 := by omega
    have hdd : (dd : ℤ) = (n : ℤ) - 1 - y.2 := by omega
    have hdiag_eval :
        ∑ d ∈ bishopDirs,
          (L_Q n ((diagT n d y).1 - (diagT n d y).2).natAbs -
            min (diagT n d y).1.toNat (diagT n d y).2.toNat) =
        (L_Q n ((aa : ℤ) - (cc : ℤ)).natAbs - min aa cc) +
        (L_Q n ((aa : ℤ) - (dd : ℤ)).natAbs - min aa dd) +
        (L_Q n ((bb : ℤ) - (cc : ℤ)).natAbs - min bb cc) +
        (L_Q n ((bb : ℤ) - (dd : ℤ)).natAbs - min bb dd) := by
      have hm1 : ((1 : ℤ), (1 : ℤ)) ∉ ({((1 : ℤ), (-1 : ℤ)), ((-1 : ℤ), (1 : ℤ)), ((-1 : ℤ), (-1 : ℤ))} : Finset (ℤ × ℤ)) := by decide
      have hm2 : ((1 : ℤ), (-1 : ℤ)) ∉ ({((-1 : ℤ), (1 : ℤ)), ((-1 : ℤ), (-1 : ℤ))} : Finset (ℤ × ℤ)) := by decide
      have hm3 : ((-1 : ℤ), (1 : ℤ)) ∉ ({((-1 : ℤ), (-1 : ℤ))} : Finset (ℤ × ℤ)) := by decide
      unfold bishopDirs
      rw [Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_insert hm3, Finset.sum_singleton]
      have t1 : diagT n (1, 1) y = (y.1, y.2) := by simp [diagT]
      have t2 : diagT n (1, -1) y = (y.1, (n : ℤ) - 1 - y.2) := by simp [diagT]
      have t3 : diagT n (-1, 1) y = ((n : ℤ) - 1 - y.1, y.2) := by simp [diagT]
      have t4 : diagT n (-1, -1) y = ((n : ℤ) - 1 - y.1, (n : ℤ) - 1 - y.2) := by simp [diagT]
      rw [t1, t2, t3, t4]
      dsimp only
      rw [← hbb, ← hdd, ← haa, ← hcc]
      simp only [Int.toNat_natCast]
      omega
    have horth_eval :
        ∑ d ∈ orthDirs,
          ((if (orthT n d y).2 = 0 ∨ (orthT n d y).2 = (n : ℤ) - 1 then 1 else 2) -
            (orthT n d y).1.toNat) =
        ((if cc = 0 ∨ dd = 0 then 1 else 2) - aa) +
        ((if cc = 0 ∨ dd = 0 then 1 else 2) - bb) +
        ((if aa = 0 ∨ bb = 0 then 1 else 2) - cc) +
        ((if aa = 0 ∨ bb = 0 then 1 else 2) - dd) := by
      have hm1 : ((1 : ℤ), (0 : ℤ)) ∉ ({((-1 : ℤ), (0 : ℤ)), ((0 : ℤ), (1 : ℤ)), ((0 : ℤ), (-1 : ℤ))} : Finset (ℤ × ℤ)) := by decide
      have hm2 : ((-1 : ℤ), (0 : ℤ)) ∉ ({((0 : ℤ), (1 : ℤ)), ((0 : ℤ), (-1 : ℤ))} : Finset (ℤ × ℤ)) := by decide
      have hm3 : ((0 : ℤ), (1 : ℤ)) ∉ ({((0 : ℤ), (-1 : ℤ))} : Finset (ℤ × ℤ)) := by decide
      unfold orthDirs
      rw [Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_insert hm3, Finset.sum_singleton]
      have t1 : orthT n (1, 0) y = (y.1, y.2) := by simp [orthT]
      have t2 : orthT n (-1, 0) y = ((n : ℤ) - 1 - y.1, y.2) := by simp [orthT]
      have t3 : orthT n (0, 1) y = (y.2, y.1) := by simp [orthT]
      have t4 : orthT n (0, -1) y = ((n : ℤ) - 1 - y.2, (n : ℤ) - 1 - y.1) := by simp [orthT]
      rw [t1, t2, t3, t4]
      dsimp only
      have ec1 : (y.2 = 0 ∨ y.2 = (n : ℤ) - 1) ↔ (cc = 0 ∨ dd = 0) := by omega
      have ec2 : (y.1 = 0 ∨ y.1 = (n : ℤ) - 1) ↔ (aa = 0 ∨ bb = 0) := by omega
      have ec3 : ((n : ℤ) - 1 - y.1 = 0 ∨ (n : ℤ) - 1 - y.1 = (n : ℤ) - 1) ↔ (aa = 0 ∨ bb = 0) := by omega
      simp only [ec1, ec2, ec3]
      rw [← hbb, ← hdd, ← haa, ← hcc]
      simp only [Int.toNat_natCast]
      omega
    rw [hdiag_eval, horth_eval]
    have harith := queen_load_arith n aa bb cc dd hn (by omega) (by omega)
    omega
  have hbound := unweighted_prefix_bound queenDirs n P hload S hSsub
  have hcnt : 32 * (n - 1) ≤ ∑ x ∈ board n, ∑ d ∈ queenDirs, if P x d then (1 : ℕ) else 0 := by
    rw [Finset.sum_comm, queenDirs_eq_union, Finset.sum_union bishopDirs_disjoint_orthDirs]
    have h1 : 24 * (n - 1) ≤
        ∑ d ∈ bishopDirs, ∑ x ∈ board n, if P x d then (1 : ℕ) else 0 := by
      have hb : ∀ d ∈ bishopDirs,
          6 * n - 6 ≤ ∑ x ∈ board n, if P x d then (1 : ℕ) else 0 := by
        intro d hd
        have hcongr : (∑ x ∈ board n, if P x d then (1 : ℕ) else 0) =
            ∑ x ∈ board n, if diagPred (L_Q n) (diagT n d x) then (1 : ℕ) else 0 := by
          refine Finset.sum_congr rfl (fun x _ => by simp only [P, hd, ↓reduceIte])
        rw [hcongr, ← L_Q_sum n hn]
        exact diag_dir_count n (by omega) (L_Q n) (L_Q_le n hn) d
      calc 24 * (n - 1)
          = ∑ _d ∈ bishopDirs, (6 * n - 6) := by
            rw [Finset.sum_const, bishopDirs_card, smul_eq_mul]; omega
        _ ≤ ∑ d ∈ bishopDirs, ∑ x ∈ board n, if P x d then (1 : ℕ) else 0 := Finset.sum_le_sum hb
    have h2 : 8 * (n - 1) ≤
        ∑ d ∈ orthDirs, ∑ x ∈ board n, if P x d then (1 : ℕ) else 0 := by
      have ho : ∀ d ∈ orthDirs,
          2 * n - 2 ≤ ∑ x ∈ board n, if P x d then (1 : ℕ) else 0 := by
        intro d hd
        have hnot : d ∉ bishopDirs := Finset.disjoint_right.mp bishopDirs_disjoint_orthDirs hd
        have hcongr : (∑ x ∈ board n, if P x d then (1 : ℕ) else 0) =
            ∑ x ∈ board n, if orthPred n (orthT n d x) then (1 : ℕ) else 0 := by
          refine Finset.sum_congr rfl (fun x _ => by simp only [P, hnot, ↓reduceIte])
        rw [hcongr]
        exact orth_dir_count n (by omega) d
      have hocard : orthDirs.card = 4 := by decide
      calc 8 * (n - 1)
          = ∑ _d ∈ orthDirs, (2 * n - 2) := by
            rw [Finset.sum_const, hocard, smul_eq_mul]; omega
        _ ≤ ∑ d ∈ orthDirs, ∑ x ∈ board n, if P x d then (1 : ℕ) else 0 := Finset.sum_le_sum ho
    omega
  rw [queenDirs_card] at hbound
  have hsq : 8 * (n * n) - 32 * (n - 1) = 8 * ((n - 2) * (n - 2)) := by
    zify [show 2 ≤ n by omega, show 1 ≤ n by omega,
          show 32 * (n - 1) ≤ 8 * (n * n) by nlinarith]
    ring
  omega

-- Section 5: Pure-Nat kernel-fast evaluators and branch-and-bound certificate verifier
-- (To be appended inside namespace A278212Proof)

def dirOfCode (c : ℕ × ℕ) : ℤ × ℤ := ((c.1 : ℤ) - 1, (c.2 : ℤ) - 1)

def bishopCodes : List (ℕ × ℕ) := [(2, 2), (2, 0), (0, 2), (0, 0)]
def queenCodes : List (ℕ × ℕ) :=
  [(2, 2), (2, 0), (0, 2), (0, 0), (2, 1), (0, 1), (1, 2), (1, 0)]

lemma bishopCodes_nodup : (bishopCodes.map dirOfCode).Nodup := by decide
lemma queenCodes_nodup : (queenCodes.map dirOfCode).Nodup := by decide
lemma bishopCodes_toFinset : (bishopCodes.map dirOfCode).toFinset = bishopDirs := by decide
lemma queenCodes_toFinset : (queenCodes.map dirOfCode).toFinset = queenDirs := by decide

def ValidCode (cd : ℕ × ℕ) : Prop :=
  cd.1 ≤ 2 ∧ cd.2 ≤ 2 ∧ cd ≠ (1, 1)

lemma validCode_validDir (cd : ℕ × ℕ) (h : ValidCode cd) : ValidDir (dirOfCode cd) := by
  rcases h with ⟨h1, h2, hne⟩
  refine ⟨?_, by simp [dirOfCode]; omega, by simp [dirOfCode]; omega,
              by simp [dirOfCode]; omega, by simp [dirOfCode]; omega⟩
  intro heq
  apply hne
  have e1 := congrArg Prod.fst heq
  have e2 := congrArg Prod.snd heq
  simp only [dirOfCode] at e1 e2
  exact Prod.ext (by omega) (by omega)

lemma bishopCodes_valid : ∀ cd ∈ bishopCodes, ValidCode cd := by
  intro cd hcd
  simp only [bishopCodes, List.mem_cons, List.not_mem_nil, or_false] at hcd
  rcases hcd with rfl | rfl | rfl | rfl <;> refine ⟨by omega, by omega, by decide⟩

lemma queenCodes_valid : ∀ cd ∈ queenCodes, ValidCode cd := by
  intro cd hcd
  simp only [queenCodes, List.mem_cons, List.not_mem_nil, or_false] at hcd
  rcases hcd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by omega, by omega, by decide⟩

def memPair (p : ℕ × ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | q :: qs => (Nat.beq p.1 q.1 && Nat.beq p.2 q.2) || memPair p qs

lemma memPair_iff (p : ℕ × ℕ) (l : List (ℕ × ℕ)) : memPair p l = true ↔ p ∈ l := by
  induction l with
  | nil => simp [memPair]
  | cons q qs ih =>
    simp only [memPair, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, List.mem_cons, ih]
    constructor
    · rintro (⟨h1, h2⟩ | hm)
      · left; exact Prod.ext h1 h2
      · right; exact hm
    · rintro (rfl | hm)
      · left; exact ⟨rfl, rfl⟩
      · right; exact hm

def stepCoord (n x s : ℕ) : Option ℕ :=
  match s with
  | 0 => if Nat.beq x 0 then none else some (Nat.sub x 1)
  | 1 => some x
  | _ => if Nat.blt (Nat.add x 1) n then some (Nat.add x 1) else none

lemma stepCoord_some (n x s x' : ℕ) (hx : x < n) (hs : s ≤ 2)
    (h : stepCoord n x s = some x') :
    x' < n ∧ (x' : ℤ) = (x : ℤ) + ((s : ℤ) - 1) := by
  match s with
  | 0 =>
    simp only [stepCoord] at h
    cases hz : Nat.beq x 0 with
    | true => simp [hz] at h
    | false =>
      simp only [hz, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      have hx0 : x ≠ 0 := fun h0 => by simp [h0] at hz
      have hsub : Nat.sub x 1 = x - 1 := rfl
      rw [hsub] at h
      omega
  | 1 =>
    simp only [stepCoord, Option.some.injEq] at h
    omega
  | 2 =>
    simp only [stepCoord] at h
    cases hlt : Nat.blt (Nat.add x 1) n with
    | false => simp [hlt] at h
    | true =>
      simp only [hlt, ↓reduceIte, Option.some.injEq] at h
      rw [Nat.blt_eq] at hlt
      have hadd : Nat.add x 1 = x + 1 := rfl
      rw [hadd] at hlt h
      omega
  | k + 3 => omega

lemma stepCoord_none (n x s : ℕ) (hx : x < n) (hs : s ≤ 2)
    (h : stepCoord n x s = none) :
    ∀ k : ℕ, 1 ≤ k →
      ¬ (0 ≤ (x : ℤ) + (k : ℤ) * ((s : ℤ) - 1) ∧ (x : ℤ) + (k : ℤ) * ((s : ℤ) - 1) < n) := by
  intro k hk
  match s with
  | 0 =>
    simp only [stepCoord] at h
    cases hz : Nat.beq x 0 with
    | false => simp [hz] at h
    | true =>
      have hx0 : x = 0 := Nat.eq_of_beq_eq_true hz
      subst hx0
      omega
  | 1 =>
    simp only [stepCoord] at h
    cases h
  | 2 =>
    simp only [stepCoord] at h
    cases hlt : Nat.blt (Nat.add x 1) n with
    | true => simp [hlt] at h
    | false =>
      have hge : ¬ (Nat.add x 1 < n) := fun h' => by
        have := Nat.blt_eq.mpr h'
        rw [hlt] at this
        cases this
      have hadd : Nat.add x 1 = x + 1 := rfl
      rw [hadd] at hge
      omega
  | m + 3 => omega

-- Bridge from Finset.sum over board n to double Finset.range sum
lemma sum_board_eq_range_sum {α : Type*} [AddCommMonoid α] (n : ℕ) (F : ℤ × ℤ → α) :
    ∑ x ∈ board n, F x =
      ∑ r ∈ Finset.range n, ∑ c ∈ Finset.range n, F ((r : ℤ), (c : ℤ)) := by
  unfold board
  rw [Finset.sum_product]
  have hIco : Finset.Ico (0 : ℤ) n = (Finset.range n).image (fun r : ℕ => (r : ℤ)) := by
    ext z
    simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
    constructor
    · intro ⟨h0, hn⟩; exact ⟨z.toNat, by omega, by omega⟩
    · rintro ⟨r, hr, rfl⟩; omega
  rw [hIco]
  have hinj : Function.Injective (fun r : ℕ => (r : ℤ)) := fun a b h => Int.ofNat.inj h
  rw [Finset.sum_image (fun a _ b _ h => hinj h)]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  exact Finset.sum_image (fun a _ b _ h => hinj h)

-- Part 5A: Pure-Nat lower-bound move evaluator
def natToIntPair (p : ℕ × ℕ) : ℤ × ℤ := ((p.1 : ℤ), (p.2 : ℤ))

def rayHitAux (n : ℕ) (S : List (ℕ × ℕ)) (sr sc : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, r, c =>
    match stepCoord n r sr, stepCoord n c sc with
    | some r', some c' => memPair (r', c') S || rayHitAux n S sr sc fuel r' c'
    | _, _ => false

def cellReachCount (n : ℕ) (S : List (ℕ × ℕ)) (r c : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], acc => acc
  | cd :: cds, acc =>
    let hit := rayHitAux n S (Nat.sub 2 cd.1) (Nat.sub 2 cd.2) n r c
    cellReachCount n S r c cds (if hit then Nat.add acc 1 else acc)

def evalMovesRow (n : ℕ) (codes S : List (ℕ × ℕ)) (r : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | c + 1, acc =>
    let acc' := if memPair (r, c) S then acc else cellReachCount n S r c codes acc
    evalMovesRow n codes S r c acc'

def evalMovesAux (n : ℕ) (codes S : List (ℕ × ℕ)) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | r + 1, acc => evalMovesAux n codes S r (evalMovesRow n codes S r n acc)

def allInBoardNat (n : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | p :: ps => Nat.blt p.1 n && Nat.blt p.2 n && allInBoardNat n ps

lemma allInBoardNat_spec (n : ℕ) (S : List (ℕ × ℕ)) (h : allInBoardNat n S = true) :
    ∀ p ∈ S, p.1 < n ∧ p.2 < n := by
  induction S with
  | nil => simp
  | cons p ps ih =>
    simp only [allInBoardNat, Bool.and_eq_true, Nat.blt_eq] at h
    intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq'
    · exact h.1
    · exact ih h.2 q hq'

lemma rayHitAux_iff (n : ℕ) (S : List (ℕ × ℕ)) (hS : ∀ p ∈ S, p.1 < n ∧ p.2 < n)
    (cd : ℕ × ℕ) (hcd : ValidCode cd) (fuel r c : ℕ) (hr : r < n) (hc : c < n) :
    rayHitAux n S (Nat.sub 2 cd.1) (Nat.sub 2 cd.2) fuel r c = true ↔
      ∃ k ∈ Finset.Icc (1 : ℤ) fuel,
        ((r : ℤ) - k * (dirOfCode cd).1, (c : ℤ) - k * (dirOfCode cd).2) ∈
          (S.map natToIntPair).toFinset := by
  have hsub1 : Nat.sub 2 cd.1 = 2 - cd.1 := rfl
  have hsub2 : Nat.sub 2 cd.2 = 2 - cd.2 := rfl
  have hs1 : Nat.sub 2 cd.1 ≤ 2 := by rw [hsub1]; omega
  have hs2 : Nat.sub 2 cd.2 ≤ 2 := by rw [hsub2]; omega
  have hneg1 : ((Nat.sub 2 cd.1 : ℕ) : ℤ) - 1 = -(dirOfCode cd).1 := by
    rw [hsub1]; simp only [dirOfCode]; have := hcd.1; omega
  have hneg2 : ((Nat.sub 2 cd.2 : ℕ) : ℤ) - 1 = -(dirOfCode cd).2 := by
    rw [hsub2]; simp only [dirOfCode]; have := hcd.2.1; omega
  induction fuel generalizing r c with
  | zero =>
    simp only [rayHitAux, Finset.mem_Icc, Bool.false_eq_true, false_iff]
    rintro ⟨k, ⟨hk1, hk0⟩, _⟩
    omega
  | succ m ih =>
    simp only [rayHitAux]
    cases hsr : stepCoord n r (Nat.sub 2 cd.1) with
    | none =>
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨k, hkI, hmem⟩
      simp only [Finset.mem_Icc, List.mem_toFinset, List.mem_map, natToIntPair] at hkI hmem
      rcases hmem with ⟨p, hpS, hpeq⟩
      have hp := hS p hpS
      have h1 := congrArg Prod.fst hpeq
      dsimp at h1
      have hno := stepCoord_none n r (Nat.sub 2 cd.1) hr hs1 hsr k.toNat (by omega)
      have hkz : (k.toNat : ℤ) = k := by omega
      rw [hkz, hneg1] at hno
      apply hno
      constructor <;> nlinarith
    | some r' =>
      cases hsc : stepCoord n c (Nat.sub 2 cd.2) with
      | none =>
        simp only [Bool.false_eq_true, false_iff]
        rintro ⟨k, hkI, hmem⟩
        simp only [Finset.mem_Icc, List.mem_toFinset, List.mem_map, natToIntPair] at hkI hmem
        rcases hmem with ⟨p, hpS, hpeq⟩
        have hp := hS p hpS
        have h2 := congrArg Prod.snd hpeq
        dsimp at h2
        have hno := stepCoord_none n c (Nat.sub 2 cd.2) hc hs2 hsc k.toNat (by omega)
        have hkz : (k.toNat : ℤ) = k := by omega
        rw [hkz, hneg2] at hno
        apply hno
        constructor <;> nlinarith
      | some c' =>
        have hr' := stepCoord_some n r (Nat.sub 2 cd.1) r' hr hs1 hsr
        have hc' := stepCoord_some n c (Nat.sub 2 cd.2) c' hc hs2 hsc
        have hih := ih r' c' hr'.1 hc'.1
        dsimp only
        rw [Bool.or_eq_true, memPair_iff]
        constructor
        · rintro (hmem | hrec)
          · refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩
            rw [List.mem_toFinset, List.mem_map]
            refine ⟨(r', c'), hmem, ?_⟩
            ext <;> dsimp [natToIntPair] <;> linarith
          · rcases hih.mp hrec with ⟨k, hkI, hmem⟩
            simp only [Finset.mem_Icc] at hkI
            refine ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
            have e1 : (r : ℤ) - (k + 1) * (dirOfCode cd).1 = (r' : ℤ) - k * (dirOfCode cd).1 := by linarith
            have e2 : (c : ℤ) - (k + 1) * (dirOfCode cd).2 = (c' : ℤ) - k * (dirOfCode cd).2 := by linarith
            rw [e1, e2]
            exact hmem
        · rintro ⟨k, hkI, hmem⟩
          simp only [Finset.mem_Icc] at hkI
          by_cases hk1 : k = 1
          · left
            subst hk1
            rw [List.mem_toFinset, List.mem_map] at hmem
            rcases hmem with ⟨p, hpS, hpeq⟩
            have h1 := congrArg Prod.fst hpeq
            have h2 := congrArg Prod.snd hpeq
            dsimp [natToIntPair] at h1 h2
            have hp : p = (r', c') := Prod.ext (by omega) (by omega)
            rwa [← hp]
          · right
            refine hih.mpr ⟨k - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
            have e1 : (r' : ℤ) - (k - 1) * (dirOfCode cd).1 = (r : ℤ) - k * (dirOfCode cd).1 := by linarith
            have e2 : (c' : ℤ) - (k - 1) * (dirOfCode cd).2 = (c : ℤ) - k * (dirOfCode cd).2 := by linarith
            rw [e1, e2]
            exact hmem

lemma evalMovesAux_le_maxMoves (n : ℕ) (codes S : List (ℕ × ℕ))
    (hnd : (codes.map dirOfCode).Nodup)
    (hvc : ∀ cd ∈ codes, ValidCode cd)
    (hsub : allInBoardNat n S = true) :
    evalMovesAux n codes S n 0 ≤ maxMoves (codes.map dirOfCode).toFinset n := by
  have hS := allInBoardNat_spec n S hsub
  let Sf : Finset (ℤ × ℤ) := (S.map natToIntPair).toFinset
  have hSf_sub : Sf ⊆ board n := by
    intro x hx
    simp only [Sf, List.mem_toFinset, List.mem_map, natToIntPair] at hx
    rcases hx with ⟨p, hpS, rfl⟩
    have hp := hS p hpS
    rw [mem_board_iff]
    omega
  have hle : moves (codes.map dirOfCode).toFinset n Sf ≤ maxMoves (codes.map dirOfCode).toFinset n :=
    Finset.le_sup (f := moves (codes.map dirOfCode).toFinset n) (Finset.mem_powerset.mpr hSf_sub)
  refine le_trans (le_of_eq ?_) hle
  rw [moves_eq_sum_reach, sum_board_eq_range_sum]
  have hmemS : ∀ r c : ℕ, memPair (r, c) S = true ↔ ((r : ℤ), (c : ℤ)) ∈ Sf := by
    intro r c
    rw [memPair_iff]
    simp only [Sf, List.mem_toFinset, List.mem_map, natToIntPair]
    constructor
    · intro h; exact ⟨(r, c), h, rfl⟩
    · rintro ⟨p, hpS, heq⟩
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      dsimp at h1 h2
      have hp : p = (r, c) := Prod.ext (by omega) (by omega)
      rwa [← hp]
  have hcell : ∀ r c : ℕ, r < n → c < n → ∀ (l : List (ℕ × ℕ)),
      (l.map dirOfCode).Nodup → (∀ cd ∈ l, ValidCode cd) →
      ∀ acc : ℕ,
        ((r : ℤ), (c : ℤ)) ∉ Sf →
        cellReachCount n S r c l acc =
          acc + ∑ d ∈ (l.map dirOfCode).toFinset, if reach n Sf ((r : ℤ), (c : ℤ)) d then 1 else 0 := by
    intro r c hr hc l
    induction l with
    | nil => intro _ _ acc _; simp [cellReachCount]
    | cons cd tl ih =>
      intro hnd' hvc' acc hnotS
      simp only [List.map_cons, List.nodup_cons] at hnd'
      have hnot : dirOfCode cd ∉ (tl.map dirOfCode).toFinset := by simpa using hnd'.1
      rw [List.map_cons, List.toFinset_cons, Finset.sum_insert hnot]
      simp only [cellReachCount]
      rw [ih hnd'.2 (fun x hx => hvc' x (by simp [hx])) _ hnotS]
      have hhit : rayHitAux n S (Nat.sub 2 cd.1) (Nat.sub 2 cd.2) n r c = true ↔
          reach n Sf ((r : ℤ), (c : ℤ)) (dirOfCode cd) := by
        rw [rayHitAux_iff n S hS cd (hvc' cd (by simp)) n r c hr hc]
        unfold reach
        exact ⟨fun h => ⟨hnotS, h⟩, fun h => h.2⟩
      by_cases hr' : reach n Sf ((r : ℤ), (c : ℤ)) (dirOfCode cd)
      · have hb : rayHitAux n S (Nat.sub 2 cd.1) (Nat.sub 2 cd.2) n r c = true := hhit.mpr hr'
        simp only [hr', hb, ↓reduceIte]
        have hadd : Nat.add acc 1 = acc + 1 := rfl
        rw [hadd]
        omega
      · have hb : rayHitAux n S (Nat.sub 2 cd.1) (Nat.sub 2 cd.2) n r c = false := by
          cases h' : rayHitAux n S (Nat.sub 2 cd.1) (Nat.sub 2 cd.2) n r c
          · rfl
          · exact absurd (hhit.mp h') hr'
        simp only [hr', hb, Bool.false_eq_true, ↓reduceIte]
        omega
  have hrow : ∀ r : ℕ, r < n → ∀ k : ℕ, k ≤ n → ∀ acc : ℕ,
      evalMovesRow n codes S r k acc =
        acc + ∑ c ∈ Finset.range k, ∑ d ∈ (codes.map dirOfCode).toFinset,
          if reach n Sf ((r : ℤ), (c : ℤ)) d then 1 else 0 := by
    intro r hr k
    induction k with
    | zero => intro _ acc; simp [evalMovesRow]
    | succ m ih =>
      intro hm acc
      simp only [evalMovesRow, Finset.sum_range_succ]
      rw [ih (by omega)]
      by_cases hmem : memPair (r, m) S = true
      · simp only [hmem, ↓reduceIte]
        have hSmem : ((r : ℤ), (m : ℤ)) ∈ Sf := (hmemS r m).mp hmem
        have hzero : ∑ d ∈ (codes.map dirOfCode).toFinset,
            (if reach n Sf ((r : ℤ), (m : ℤ)) d then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero (fun d _ => ?_)
          rw [if_neg]; intro h; exact h.1 hSmem
        omega
      · have hmemf : memPair (r, m) S = false := Bool.eq_false_iff.mpr hmem
        simp only [hmemf, Bool.false_eq_true, ↓reduceIte]
        have hnotS : ((r : ℤ), (m : ℤ)) ∉ Sf := fun h => hmem ((hmemS r m).mpr h)
        rw [hcell r m hr (by omega) codes hnd hvc acc hnotS]
        omega
  have hall : ∀ k : ℕ, k ≤ n → ∀ acc : ℕ,
      evalMovesAux n codes S k acc =
        acc + ∑ r ∈ Finset.range k, ∑ c ∈ Finset.range n, ∑ d ∈ (codes.map dirOfCode).toFinset,
          if reach n Sf ((r : ℤ), (c : ℤ)) d then 1 else 0 := by
    intro k
    induction k with
    | zero => intro _ acc; simp [evalMovesAux]
    | succ m ih =>
      intro hm acc
      simp only [evalMovesAux, Finset.sum_range_succ]
      rw [ih (by omega), hrow m (by omega) n le_rfl acc]
      omega
  simpa using hall n le_rfl 0

-- Part 5B: Pure-Nat branch-and-bound dual certificate checker
inductive CertTree where
  | leaf (D : ℕ) (grids : List (List (List ℕ)))
  | branch (r c : ℕ) (t0 t1 : CertTree)

def gridAt (g : List (List ℕ)) (r c : ℕ) : ℕ :=
  (g.getD r []).getD c 0

def rayLoadAux (n : ℕ) (g : List (List ℕ)) (sr sc : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, r, c, acc =>
    let acc' := Nat.add acc (gridAt g r c)
    match stepCoord n r sr, stepCoord n c sc with
    | some r', some c' => rayLoadAux n g sr sc fuel r' c' acc'
    | _, _ => acc'

def rayLoad (n : ℕ) (g : List (List ℕ)) (cd : ℕ × ℕ) (r c : ℕ) : ℕ :=
  rayLoadAux n g cd.1 cd.2 n r c 0

def rowSum (row : List ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | c + 1, acc => rowSum row c (Nat.add acc (row.getD c 0))

def gridSumAux (n : ℕ) (g : List (List ℕ)) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | r + 1, acc => gridSumAux n g r (rowSum (g.getD r []) n acc)

def rowBounded (D : ℕ) (row : List ℕ) : ℕ → Bool
  | 0 => true
  | c + 1 => Nat.ble (row.getD c 0) D && rowBounded D row c

def gridBoundedAux (n D : ℕ) (g : List (List ℕ)) : ℕ → Bool
  | 0 => true
  | r + 1 => rowBounded D (g.getD r []) n && gridBoundedAux n D g r

def allGridsBounded (n D : ℕ) : List (List (List ℕ)) → Bool
  | [] => true
  | g :: gs => gridBoundedAux n D g n && allGridsBounded n D gs

def sumAllGrids (n : ℕ) : List (List (List ℕ)) → ℕ → ℕ
  | [], acc => acc
  | g :: gs, acc => sumAllGrids n gs (gridSumAux n g n acc)

def cellLoadAux (n r c : ℕ) : List (ℕ × ℕ) → List (List (List ℕ)) → ℕ → ℕ
  | cd :: cds, g :: gs, acc => cellLoadAux n r c cds gs (Nat.add acc (rayLoad n g cd r c))
  | _, _, acc => acc

def evalCellsRow (n cap r : ℕ) (codes : List (ℕ × ℕ)) (grids : List (List (List ℕ)))
    (f0 f1 : List (ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, pos, neg => (pos, neg)
  | c + 1, pos, neg =>
    let ld := cellLoadAux n r c codes grids 0
    if memPair (r, c) f1 then
      evalCellsRow n cap r codes grids f0 f1 c (Nat.add pos cap) (Nat.add neg ld)
    else if memPair (r, c) f0 then
      evalCellsRow n cap r codes grids f0 f1 c pos neg
    else
      evalCellsRow n cap r codes grids f0 f1 c pos (Nat.add neg (Nat.sub ld cap))

def evalCells (n cap : ℕ) (codes : List (ℕ × ℕ)) (grids : List (List (List ℕ)))
    (f0 f1 : List (ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, pos, neg => (pos, neg)
  | r + 1, pos, neg =>
    let pn := evalCellsRow n cap r codes grids f0 f1 n pos neg
    evalCells n cap codes grids f0 f1 r pn.1 pn.2

def checkLeaf (n : ℕ) (codes : List (ℕ × ℕ)) (ub : ℕ)
    (f0 f1 : List (ℕ × ℕ)) (D : ℕ) (grids : List (List (List ℕ))) : Bool :=
  Nat.blt 0 D &&
  Nat.beq grids.length codes.length &&
  allGridsBounded n D grids &&
  let sumW := sumAllGrids n grids 0
  let cap := Nat.mul D codes.length
  let pn := evalCells n cap codes grids f0 f1 n 0 0
  Nat.blt
    (Nat.add (Nat.mul D (Nat.mul codes.length (Nat.mul n n))) pn.2)
    (Nat.add (Nat.add sumW pn.1) (Nat.mul D (Nat.add ub 1)))

def checkTree (n : ℕ) (codes : List (ℕ × ℕ)) (ub : ℕ)
    (f0 f1 : List (ℕ × ℕ)) : CertTree → Bool
  | .leaf D grids => checkLeaf n codes ub f0 f1 D grids
  | .branch r c t0 t1 =>
      checkTree n codes ub ((r, c) :: f0) f1 t0 &&
      checkTree n codes ub f0 ((r, c) :: f1) t1

-- Soundness proofs for pure-Nat helpers
lemma rowBounded_spec (D : ℕ) (row : List ℕ) (k : ℕ) (h : rowBounded D row k = true) :
    ∀ c < k, row.getD c 0 ≤ D := by
  induction k with
  | zero => intro c hc; omega
  | succ m ih =>
    simp only [rowBounded, Bool.and_eq_true, Nat.ble_eq] at h
    intro c hc
    by_cases hcm : c = m
    · subst hcm; exact h.1
    · exact ih h.2 c (by omega)

lemma gridBoundedAux_spec (n D : ℕ) (g : List (List ℕ)) (k : ℕ)
    (h : gridBoundedAux n D g k = true) :
    ∀ r < k, ∀ c < n, gridAt g r c ≤ D := by
  induction k with
  | zero => intro r hr; omega
  | succ m ih =>
    simp only [gridBoundedAux, Bool.and_eq_true] at h
    intro r hr c hc
    by_cases hrm : r = m
    · subst hrm; exact rowBounded_spec D (g.getD r []) n h.1 c hc
    · exact ih h.2 r (by omega) c hc

lemma allGridsBounded_spec (n D : ℕ) (grids : List (List (List ℕ)))
    (h : allGridsBounded n D grids = true) :
    ∀ g ∈ grids, ∀ r < n, ∀ c < n, gridAt g r c ≤ D := by
  induction grids with
  | nil => simp
  | cons g gs ih =>
    simp only [allGridsBounded, Bool.and_eq_true] at h
    intro g' hg'
    simp only [List.mem_cons] at hg'
    rcases hg' with rfl | hg''
    · exact gridBoundedAux_spec n D g' n h.1
    · exact ih h.2 g' hg''

lemma rowSum_spec (row : List ℕ) (k acc : ℕ) :
    rowSum row k acc = acc + ∑ c ∈ Finset.range k, row.getD c 0 := by
  induction k generalizing acc with
  | zero => simp [rowSum]
  | succ m ih =>
    simp only [rowSum, Finset.sum_range_succ]
    rw [ih]
    have hadd : Nat.add acc (row.getD m 0) = acc + row.getD m 0 := rfl
    rw [hadd]
    omega

lemma gridSumAux_spec (n : ℕ) (g : List (List ℕ)) (k acc : ℕ) :
    gridSumAux n g k acc =
      acc + ∑ r ∈ Finset.range k, ∑ c ∈ Finset.range n, gridAt g r c := by
  induction k generalizing acc with
  | zero => simp [gridSumAux]
  | succ m ih =>
    simp only [gridSumAux, Finset.sum_range_succ]
    rw [ih, rowSum_spec]
    dsimp [gridAt]
    omega

lemma sumAllGrids_spec (n : ℕ) (grids : List (List (List ℕ))) (acc : ℕ) :
    sumAllGrids n grids acc =
      acc + (grids.map (fun g => ∑ x ∈ board n, gridAt g x.1.toNat x.2.toNat)).sum := by
  induction grids generalizing acc with
  | nil => simp [sumAllGrids]
  | cons g gs ih =>
    simp only [sumAllGrids, List.map_cons, List.sum_cons]
    rw [ih, gridSumAux_spec, sum_board_eq_range_sum]
    simp only [Int.toNat_natCast]
    omega

lemma rayLoadAux_spec (n : ℕ) (g : List (List ℕ)) (cd : ℕ × ℕ) (hcd : ValidCode cd)
    (fuel r c acc : ℕ) (hr : r < n) (hc : c < n) :
    rayLoadAux n g cd.1 cd.2 fuel r c acc =
      acc + ∑ t ∈ Finset.range fuel,
        if ((r : ℤ) + (t : ℤ) * (dirOfCode cd).1, (c : ℤ) + (t : ℤ) * (dirOfCode cd).2) ∈ board n
        then gridAt g (((r : ℤ) + (t : ℤ) * (dirOfCode cd).1).toNat)
                      (((c : ℤ) + (t : ℤ) * (dirOfCode cd).2).toNat)
        else 0 := by
  induction fuel generalizing r c acc with
  | zero => simp [rayLoadAux]
  | succ m ih =>
    simp only [rayLoadAux]
    rw [Finset.sum_range_succ']
    have h0 : ((r : ℤ) + (0 : ℕ) * (dirOfCode cd).1, (c : ℤ) + (0 : ℕ) * (dirOfCode cd).2) ∈ board n := by
      rw [mem_board_iff]; simp; omega
    have hterm0 :
        (if ((r : ℤ) + (0 : ℕ) * (dirOfCode cd).1, (c : ℤ) + (0 : ℕ) * (dirOfCode cd).2) ∈ board n
         then gridAt g (((r : ℤ) + (0 : ℕ) * (dirOfCode cd).1).toNat)
                       (((c : ℤ) + (0 : ℕ) * (dirOfCode cd).2).toNat)
         else 0) = gridAt g r c := by
      rw [if_pos h0]
      simp only [Nat.cast_zero, zero_mul, add_zero, Int.toNat_natCast]
    rw [hterm0]
    have hadd : Nat.add acc (gridAt g r c) = acc + gridAt g r c := rfl
    cases hsr : stepCoord n r cd.1 with
    | none =>
      dsimp only
      have hzero :
          ∑ t ∈ Finset.range m,
            (if ((r : ℤ) + ((t + 1 : ℕ) : ℤ) * (dirOfCode cd).1,
                 (c : ℤ) + ((t + 1 : ℕ) : ℤ) * (dirOfCode cd).2) ∈ board n
             then gridAt g (((r : ℤ) + ((t + 1 : ℕ) : ℤ) * (dirOfCode cd).1).toNat)
                           (((c : ℤ) + ((t + 1 : ℕ) : ℤ) * (dirOfCode cd).2).toNat)
             else 0) = 0 := by
        refine Finset.sum_eq_zero (fun t _ => ?_)
        rw [if_neg]
        rw [mem_board_iff]
        intro hmem
        have hno := stepCoord_none n r cd.1 hr hcd.1 hsr (t + 1) (by omega)
        exact hno ⟨hmem.1, hmem.2.1⟩
      rw [hzero, hadd]
      omega
    | some r' =>
      cases hsc : stepCoord n c cd.2 with
      | none =>
        dsimp only
        have hzero :
            ∑ t ∈ Finset.range m,
              (if ((r : ℤ) + ((t + 1 : ℕ) : ℤ) * (dirOfCode cd).1,
                   (c : ℤ) + ((t + 1 : ℕ) : ℤ) * (dirOfCode cd).2) ∈ board n
               then gridAt g (((r : ℤ) + ((t + 1 : ℕ) : ℤ) * (dirOfCode cd).1).toNat)
                             (((c : ℤ) + ((t + 1 : ℕ) : ℤ) * (dirOfCode cd).2).toNat)
               else 0) = 0 := by
          refine Finset.sum_eq_zero (fun t _ => ?_)
          rw [if_neg]
          rw [mem_board_iff]
          intro hmem
          have hno := stepCoord_none n c cd.2 hc hcd.2.1 hsc (t + 1) (by omega)
          exact hno ⟨hmem.2.2.1, hmem.2.2.2⟩
        rw [hzero, hadd]
        omega
      | some c' =>
        dsimp only
        have hr' := stepCoord_some n r cd.1 r' hr hcd.1 hsr
        have hc' := stepCoord_some n c cd.2 c' hc hcd.2.1 hsc
        rw [ih r' c' (Nat.add acc (gridAt g r c)) hr'.1 hc'.1, hadd]
        have hshift :
            ∑ t ∈ Finset.range m,
              (if ((r' : ℤ) + (t : ℤ) * (dirOfCode cd).1, (c' : ℤ) + (t : ℤ) * (dirOfCode cd).2) ∈ board n
               then gridAt g (((r' : ℤ) + (t : ℤ) * (dirOfCode cd).1).toNat)
                             (((c' : ℤ) + (t : ℤ) * (dirOfCode cd).2).toNat)
               else 0) =
            ∑ t ∈ Finset.range m,
              (if ((r : ℤ) + ((t + 1 : ℕ) : ℤ) * (dirOfCode cd).1,
                   (c : ℤ) + ((t + 1 : ℕ) : ℤ) * (dirOfCode cd).2) ∈ board n
               then gridAt g (((r : ℤ) + ((t + 1 : ℕ) : ℤ) * (dirOfCode cd).1).toNat)
                             (((c : ℤ) + ((t + 1 : ℕ) : ℤ) * (dirOfCode cd).2).toNat)
               else 0) := by
          refine Finset.sum_congr rfl (fun t _ => ?_)
          have e1 : (r' : ℤ) + (t : ℤ) * (dirOfCode cd).1 =
              (r : ℤ) + ((t + 1 : ℕ) : ℤ) * (dirOfCode cd).1 := by
            simp only [dirOfCode] at hr' ⊢; push_cast; linarith
          have e2 : (c' : ℤ) + (t : ℤ) * (dirOfCode cd).2 =
              (c : ℤ) + ((t + 1 : ℕ) : ℤ) * (dirOfCode cd).2 := by
            simp only [dirOfCode] at hc' ⊢; push_cast; linarith
          rw [e1, e2]
        rw [hshift]
        omega

lemma sum_prefixMem_eq_rayLoad (n : ℕ) (g : List (List ℕ)) (cd : ℕ × ℕ) (hcd : ValidCode cd)
    (r c : ℕ) (hr : r < n) (hc : c < n) :
    (∑ x ∈ board n, if prefixMem n x (dirOfCode cd) ((r : ℤ), (c : ℤ)) then gridAt g x.1.toNat x.2.toNat else 0) =
      rayLoad n g cd r c := by
  unfold rayLoad
  rw [rayLoadAux_spec n g cd hcd n r c 0 hr hc, zero_add]
  have hL :
      (∑ x ∈ board n, if prefixMem n x (dirOfCode cd) ((r : ℤ), (c : ℤ)) then gridAt g x.1.toNat x.2.toNat else 0) =
      ∑ x ∈ (board n).filter (fun x => prefixMem n x (dirOfCode cd) ((r : ℤ), (c : ℤ))), gridAt g x.1.toNat x.2.toNat := by
    rw [Finset.sum_filter]
  have hR :
      (∑ t ∈ Finset.range n,
        if ((r : ℤ) + (t : ℤ) * (dirOfCode cd).1, (c : ℤ) + (t : ℤ) * (dirOfCode cd).2) ∈ board n
        then gridAt g (((r : ℤ) + (t : ℤ) * (dirOfCode cd).1).toNat)
                      (((c : ℤ) + (t : ℤ) * (dirOfCode cd).2).toNat)
        else 0) =
      ∑ t ∈ (Finset.range n).filter (fun t : ℕ =>
        ((r : ℤ) + (t : ℤ) * (dirOfCode cd).1, (c : ℤ) + (t : ℤ) * (dirOfCode cd).2) ∈ board n),
        gridAt g (((r : ℤ) + (t : ℤ) * (dirOfCode cd).1).toNat)
                 (((c : ℤ) + (t : ℤ) * (dirOfCode cd).2).toNat) := by
    rw [Finset.sum_filter]
  rw [hL, hR]
  have hvd := validCode_validDir cd hcd
  symm
  refine Finset.sum_bij
    (fun t _ => ((r : ℤ) + (t : ℤ) * (dirOfCode cd).1, (c : ℤ) + (t : ℤ) * (dirOfCode cd).2)) ?_ ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_range] at ht
    simp only [Finset.mem_filter]
    refine ⟨ht.2, (t : ℤ), Finset.mem_Icc.mpr ⟨Nat.cast_nonneg t, by omega⟩, ?_⟩
    ext <;> dsimp <;> ring
  · intro t1 _ t2 _ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp at h1 h2
    rcases hvd with ⟨hdne, hd1l, hd1u, hd2l, hd2u⟩
    have hdir : (dirOfCode cd).1 = 1 ∨ (dirOfCode cd).1 = -1 ∨
                (dirOfCode cd).2 = 1 ∨ (dirOfCode cd).2 = -1 := by
      by_contra h
      push Not at h
      exact hdne (Prod.ext (by omega) (by omega))
    rcases hdir with h | h | h | h <;> nlinarith
  · intro x hx
    simp only [Finset.mem_filter, mem_board_iff] at hx
    rcases hx with ⟨hxb, j, hjI, hyeq⟩
    simp only [Finset.mem_Icc] at hjI
    have hx1 : x.1 = (r : ℤ) + j * (dirOfCode cd).1 := by
      have := congrArg Prod.fst hyeq; dsimp at this; linarith
    have hx2 : x.2 = (c : ℤ) + j * (dirOfCode cd).2 := by
      have := congrArg Prod.snd hyeq; dsimp at this; linarith
    have hjn : j < n := by
      rcases hvd with ⟨hdne, hd1l, hd1u, hd2l, hd2u⟩
      have hdir : (dirOfCode cd).1 = 1 ∨ (dirOfCode cd).1 = -1 ∨
                  (dirOfCode cd).2 = 1 ∨ (dirOfCode cd).2 = -1 := by
        by_contra h
        push Not at h
        exact hdne (Prod.ext (by omega) (by omega))
      rcases hdir with h | h | h | h <;> nlinarith
    refine ⟨j.toNat, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range, mem_board_iff]
      have hjz : (j.toNat : ℤ) = j := by omega
      rw [hjz]
      exact ⟨by omega, by omega, by omega, by omega, by omega⟩
    · have hjz : (j.toNat : ℤ) = j := by omega
      rw [hjz]
      exact Prod.ext hx1.symm hx2.symm
  · intro t _
    rfl

lemma cellLoadAux_spec (n r c : ℕ) (codes : List (ℕ × ℕ)) (grids : List (List (List ℕ))) (acc : ℕ) :
    cellLoadAux n r c codes grids acc =
      acc + ((codes.zip grids).map (fun cg => rayLoad n cg.2 cg.1 r c)).sum := by
  induction codes generalizing grids acc with
  | nil => simp [cellLoadAux]
  | cons cd cds ih =>
    cases grids with
    | nil => simp [cellLoadAux]
    | cons g gs =>
      simp only [cellLoadAux, List.zip_cons_cons, List.map_cons, List.sum_cons]
      rw [ih gs]
      have hadd : Nat.add acc (rayLoad n g cd r c) = acc + rayLoad n g cd r c := rfl
      rw [hadd]
      omega

lemma zip_lookup_zero {α β : Type*} [DecidableEq α] (ks : List α) (vs : List β)
    (f : α → β → ℕ) (d : α) (hnot : d ∉ ks) :
    ((ks.zip vs).map (fun kv => if kv.1 = d then f kv.1 kv.2 else 0)).sum = 0 := by
  induction ks generalizing vs with
  | nil => simp
  | cons k tl ih =>
    cases vs with
    | nil => simp
    | cons v vtl =>
      have hkd : k ≠ d := fun h => hnot (h ▸ List.mem_cons_self)
      have hnot' : d ∉ tl := fun h => hnot (List.mem_cons_of_mem k h)
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, hkd, ↓reduceIte, zero_add]
      exact ih vtl hnot'

lemma zip_lookup_le {α β : Type*} [DecidableEq α] (ks : List α) (vs : List β)
    (f : α → β → ℕ) (D : ℕ) (hnd : ks.Nodup) (hf : ∀ kv ∈ ks.zip vs, f kv.1 kv.2 ≤ D) (d : α) :
    ((ks.zip vs).map (fun kv => if kv.1 = d then f kv.1 kv.2 else 0)).sum ≤ D := by
  induction ks generalizing vs with
  | nil => simp
  | cons k tl ih =>
    cases vs with
    | nil => simp
    | cons v vtl =>
      rw [List.nodup_cons] at hnd
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
      by_cases hkd : k = d
      · subst hkd
        rw [if_pos rfl, zip_lookup_zero tl vtl f k hnd.1, add_zero]
        exact hf (k, v) (by simp)
      · rw [if_neg hkd, zero_add]
        exact ih vtl hnd.2 (fun kv hkv => hf kv (by simp [hkv]))

lemma sum_toFinset_zip_lookup {α β : Type*} [DecidableEq α] (ks : List α) (vs : List β)
    (f : α → β → ℕ) (hnd : ks.Nodup) :
    ∑ d ∈ ks.toFinset, ((ks.zip vs).map (fun kv => if kv.1 = d then f kv.1 kv.2 else 0)).sum =
      ((ks.zip vs).map (fun kv => f kv.1 kv.2)).sum := by
  induction ks generalizing vs with
  | nil => simp
  | cons k tl ih =>
    cases vs with
    | nil => simp
    | cons v vtl =>
      rw [List.nodup_cons] at hnd
      have hnot : k ∉ tl.toFinset := by simpa using hnd.1
      rw [List.toFinset_cons, Finset.sum_insert hnot]
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, ↓reduceIte]
      rw [zip_lookup_zero tl vtl f k hnd.1, add_zero]
      have htail :
          ∑ d ∈ tl.toFinset,
            ((if k = d then f k v else 0) +
              ((tl.zip vtl).map (fun kv => if kv.1 = d then f kv.1 kv.2 else 0)).sum) =
          ∑ d ∈ tl.toFinset,
            ((tl.zip vtl).map (fun kv => if kv.1 = d then f kv.1 kv.2 else 0)).sum := by
        refine Finset.sum_congr rfl (fun d hd => ?_)
        have hkd : k ≠ d := fun h => hnot (h ▸ hd)
        simp [hkd]
      rw [htail, ih vtl hnd.2]

lemma finset_sum_list_map {ι α : Type*} (s : Finset ι) (l : List α) (f : ι → α → ℕ) :
    ∑ i ∈ s, (l.map (fun a => f i a)).sum = (l.map (fun a => ∑ i ∈ s, f i a)).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

lemma map_snd_zip_eq {α β γ : Type*} (ks : List α) (vs : List β) (f : β → γ)
    (hlen : vs.length = ks.length) :
    (ks.zip vs).map (fun kv => f kv.2) = vs.map f := by
  induction ks generalizing vs with
  | nil =>
    cases vs with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons k tl ih =>
    cases vs with
    | nil => simp at hlen
    | cons v vtl =>
      simp only [List.zip_cons_cons, List.map_cons]
      congr 1
      exact ih vtl (by simpa using hlen)

lemma zip_map_left {α β γ : Type*} (ks : List α) (vs : List β) (g : α → γ) :
    (ks.map g).zip vs = (ks.zip vs).map (fun kv => (g kv.1, kv.2)) := by
  induction ks generalizing vs with
  | nil => simp
  | cons k tl ih =>
    cases vs with
    | nil => simp
    | cons v vtl =>
      simp only [List.map_cons, List.zip_cons_cons]
      congr 1
      exact ih vtl

lemma evalCellsRow_spec (n cap r : ℕ) (codes : List (ℕ × ℕ)) (grids : List (List (List ℕ)))
    (f0 f1 : List (ℕ × ℕ)) (k pos neg : ℕ) :
    ((evalCellsRow n cap r codes grids f0 f1 k pos neg).1 : ℤ) -
      ((evalCellsRow n cap r codes grids f0 f1 k pos neg).2 : ℤ) =
    ((pos : ℤ) - (neg : ℤ)) +
      ∑ c ∈ Finset.range k,
        let delta : ℤ := (cap : ℤ) - (cellLoadAux n r c codes grids 0 : ℤ)
        if memPair (r, c) f1 then delta
        else if memPair (r, c) f0 then 0
        else min 0 delta := by
  induction k generalizing pos neg with
  | zero => simp [evalCellsRow]
  | succ m ih =>
    simp only [evalCellsRow, Finset.sum_range_succ]
    by_cases h1 : memPair (r, m) f1 = true
    · simp only [h1, ↓reduceIte]
      rw [ih]
      have ha1 : Nat.add pos cap = pos + cap := rfl
      have ha2 : Nat.add neg (cellLoadAux n r m codes grids 0) =
          neg + cellLoadAux n r m codes grids 0 := rfl
      rw [ha1, ha2]
      push_cast
      ring
    · have h1f : memPair (r, m) f1 = false := Bool.eq_false_iff.mpr h1
      simp only [h1f, Bool.false_eq_true, ↓reduceIte]
      by_cases h0 : memPair (r, m) f0 = true
      · simp only [h0, ↓reduceIte]
        rw [ih]
        ring
      · have h0f : memPair (r, m) f0 = false := Bool.eq_false_iff.mpr h0
        simp only [h0f, Bool.false_eq_true, ↓reduceIte]
        rw [ih]
        have hs : Nat.sub (cellLoadAux n r m codes grids 0) cap =
            cellLoadAux n r m codes grids 0 - cap := rfl
        have ha : Nat.add neg (cellLoadAux n r m codes grids 0 - cap) =
            neg + (cellLoadAux n r m codes grids 0 - cap) := rfl
        rw [hs, ha]
        have hmin : -(((cellLoadAux n r m codes grids 0 - cap : ℕ) : ℤ)) =
            min 0 ((cap : ℤ) - (cellLoadAux n r m codes grids 0 : ℤ)) := by
          omega
        push_cast
        linarith

lemma evalCells_spec (n cap : ℕ) (codes : List (ℕ × ℕ)) (grids : List (List (List ℕ)))
    (f0 f1 : List (ℕ × ℕ)) (k pos neg : ℕ) :
    ((evalCells n cap codes grids f0 f1 k pos neg).1 : ℤ) -
      ((evalCells n cap codes grids f0 f1 k pos neg).2 : ℤ) =
    ((pos : ℤ) - (neg : ℤ)) +
      ∑ r ∈ Finset.range k, ∑ c ∈ Finset.range n,
        let delta : ℤ := (cap : ℤ) - (cellLoadAux n r c codes grids 0 : ℤ)
        if memPair (r, c) f1 then delta
        else if memPair (r, c) f0 then 0
        else min 0 delta := by
  induction k generalizing pos neg with
  | zero => simp [evalCells]
  | succ m ih =>
    simp only [evalCells, Finset.sum_range_succ]
    rw [ih, evalCellsRow_spec]
    ring

lemma checkLeaf_sound (n : ℕ) (codes : List (ℕ × ℕ)) (ub : ℕ)
    (hnd : (codes.map dirOfCode).Nodup)
    (hvc : ∀ cd ∈ codes, ValidCode cd)
    (f0 f1 : List (ℕ × ℕ)) (D : ℕ) (grids : List (List (List ℕ)))
    (hchk : checkLeaf n codes ub f0 f1 D grids = true)
    (S : Finset (ℤ × ℤ)) (hS : S ⊆ board n)
    (hf0 : ∀ p ∈ f0, ((p.1 : ℤ), (p.2 : ℤ)) ∉ S)
    (hf1 : ∀ p ∈ f1, ((p.1 : ℤ), (p.2 : ℤ)) ∈ S) :
    moves (codes.map dirOfCode).toFinset n S ≤ ub := by
  unfold checkLeaf at hchk
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hchk
  rcases hchk with ⟨⟨⟨hD, hlen⟩, hbnd_raw⟩, hineq_nat⟩
  have hbnd := allGridsBounded_spec n D grids hbnd_raw
  let dirs : List (ℤ × ℤ) := codes.map dirOfCode
  have hlen_dirs : grids.length = dirs.length := by simp [dirs, hlen]
  have hcard_dirs : dirs.toFinset.card = codes.length := by
    rw [List.toFinset_card_of_nodup hnd]
    simp only [List.length_map]
  let w : (ℤ × ℤ) → (ℤ × ℤ) → ℕ := fun x d =>
    ((dirs.zip grids).map (fun dg => if dg.1 = d then gridAt dg.2 x.1.toNat x.2.toNat else 0)).sum
  have hw : ∀ x ∈ board n, ∀ d ∈ dirs.toFinset, w x d ≤ D := by
    intro x hx d _
    have hxb := (mem_board_iff n x).mp hx
    refine zip_lookup_le dirs grids (fun _ g => gridAt g x.1.toNat x.2.toNat) D hnd ?_ d
    intro dg hdg
    exact hbnd dg.2 (List.of_mem_zip hdg).2 x.1.toNat (by omega) x.2.toNat (by omega)
  have hmain := weighted_prefix_bound dirs.toFinset n D w hw S hS
  dsimp only at hmain
  have hsumW : (∑ x ∈ board n, ∑ d ∈ dirs.toFinset, (w x d : ℤ)) = (sumAllGrids n grids 0 : ℤ) := by
    have hnat : (∑ x ∈ board n, ∑ d ∈ dirs.toFinset, w x d) = sumAllGrids n grids 0 := by
      have hinner : ∀ x ∈ board n,
          (∑ d ∈ dirs.toFinset, w x d) =
            ((dirs.zip grids).map (fun dg => gridAt dg.2 x.1.toNat x.2.toNat)).sum := by
        intro x _
        exact sum_toFinset_zip_lookup dirs grids (fun _ g => gridAt g x.1.toNat x.2.toNat) hnd
      rw [Finset.sum_congr rfl hinner, finset_sum_list_map]
      rw [map_snd_zip_eq dirs grids (fun g => ∑ x ∈ board n, gridAt g x.1.toNat x.2.toNat) hlen_dirs]
      rw [sumAllGrids_spec, zero_add]
    exact_mod_cast hnat
  have hload_eq : ∀ r c : ℕ, r < n → c < n →
      (∑ x ∈ board n, ∑ d ∈ dirs.toFinset,
        if prefixMem n x d ((r : ℤ), (c : ℤ)) then w x d else 0) =
      cellLoadAux n r c codes grids 0 := by
    intro r c hr hc
    rw [Finset.sum_comm]
    have hswap : ∀ d ∈ dirs.toFinset,
        (∑ x ∈ board n, if prefixMem n x d ((r : ℤ), (c : ℤ)) then w x d else 0) =
        ((dirs.zip grids).map (fun dg =>
          if dg.1 = d then
            ∑ x ∈ board n,
              if prefixMem n x dg.1 ((r : ℤ), (c : ℤ)) then gridAt dg.2 x.1.toNat x.2.toNat else 0
          else 0)).sum := by
      intro d _
      have hstep : ∀ x ∈ board n,
          (if prefixMem n x d ((r : ℤ), (c : ℤ)) then w x d else 0) =
          ((dirs.zip grids).map (fun dg =>
            if dg.1 = d then
              if prefixMem n x dg.1 ((r : ℤ), (c : ℤ)) then gridAt dg.2 x.1.toNat x.2.toNat else 0
            else 0)).sum := by
        intro x _
        dsimp only [w]
        by_cases hp : prefixMem n x d ((r : ℤ), (c : ℤ))
        · simp only [hp, ↓reduceIte]
          congr 1
          refine List.map_congr_left (fun dg _ => ?_)
          by_cases heq : dg.1 = d
          · subst heq; simp [hp]
          · simp [heq]
        · simp only [hp, ↓reduceIte]
          symm
          refine List.sum_eq_zero (fun v hv => ?_)
          rw [List.mem_map] at hv
          rcases hv with ⟨dg, _, rfl⟩
          by_cases heq : dg.1 = d
          · subst heq; simp [hp]
          · simp [heq]
      rw [Finset.sum_congr rfl hstep, finset_sum_list_map]
      congr 1
      refine List.map_congr_left (fun dg _ => ?_)
      by_cases heq : dg.1 = d
      · simp [heq]
      · simp [heq]
    rw [Finset.sum_congr rfl hswap]
    rw [sum_toFinset_zip_lookup dirs grids
          (fun d g => ∑ x ∈ board n,
            if prefixMem n x d ((r : ℤ), (c : ℤ)) then gridAt g x.1.toNat x.2.toNat else 0) hnd]
    rw [cellLoadAux_spec, zero_add]
    dsimp only [dirs]
    rw [zip_map_left, List.map_map]
    congr 1
    refine List.map_congr_left (fun cg hcg => ?_)
    exact sum_prefixMem_eq_rayLoad n cg.2 cg.1 (hvc cg.1 (List.of_mem_zip hcg).1) r c hr hc
  let cap := Nat.mul D codes.length
  let pn := evalCells n cap codes grids f0 f1 n 0 0
  have hpn : (pn.1 : ℤ) - (pn.2 : ℤ) ≤
      ∑ y ∈ S, ((D * dirs.toFinset.card : ℤ) -
        ((∑ x ∈ board n, ∑ d ∈ dirs.toFinset, if prefixMem n x d y then w x d else 0 : ℕ) : ℤ)) := by
    have hev := evalCells_spec n cap codes grids f0 f1 n 0 0
    dsimp only [pn]
    rw [hev]
    simp only [Nat.cast_zero, sub_self, zero_add]
    have hSrw :
        ∑ y ∈ S, ((D * dirs.toFinset.card : ℤ) -
          ((∑ x ∈ board n, ∑ d ∈ dirs.toFinset, if prefixMem n x d y then w x d else 0 : ℕ) : ℤ)) =
        ∑ y ∈ board n, if y ∈ S then ((D * dirs.toFinset.card : ℤ) -
          ((∑ x ∈ board n, ∑ d ∈ dirs.toFinset, if prefixMem n x d y then w x d else 0 : ℕ) : ℤ)) else 0 := by
      rw [← Finset.sum_filter]
      have hf : (board n).filter (fun y => y ∈ S) = S := by
        ext y; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hy => hS hy
      rw [hf]
    rw [hSrw, sum_board_eq_range_sum]
    refine Finset.sum_le_sum (fun r hr => Finset.sum_le_sum (fun c hc => ?_))
    rw [Finset.mem_range] at hr hc
    have hld := hload_eq r c hr hc
    have hcap : (cap : ℤ) = (D : ℤ) * (dirs.toFinset.card : ℤ) := by
      rw [hcard_dirs]; dsimp only [cap]; exact Nat.cast_mul D codes.length
    rw [hld, hcap]
    by_cases h1 : memPair (r, c) f1 = true
    · simp only [h1]
      have hmemS : ((r : ℤ), (c : ℤ)) ∈ S := hf1 (r, c) ((memPair_iff (r, c) f1).mp h1)
      simp [hmemS]
    · simp only [h1]
      by_cases h0 : memPair (r, c) f0 = true
      · simp only [h0]
        have hnotS : ((r : ℤ), (c : ℤ)) ∉ S := hf0 (r, c) ((memPair_iff (r, c) f0).mp h0)
        simp [hnotS]
      · simp only [h0]
        by_cases hmemS : ((r : ℤ), (c : ℤ)) ∈ S
        · simp only [hmemS, ↓reduceIte]; exact min_le_right _ _
        · simp only [hmemS, ↓reduceIte]; exact min_le_left _ _
  have hineq_nat' : D * (codes.length * (n * n)) + pn.2 <
      sumAllGrids n grids 0 + pn.1 + D * (ub + 1) := hineq_nat
  have hineq_int :
      (D : ℤ) * ((codes.length * (n * n) : ℕ) : ℤ) + (pn.2 : ℤ) <
      (sumAllGrids n grids 0 : ℤ) + (pn.1 : ℤ) + (D : ℤ) * ((ub : ℤ) + 1) := by
    have hcast : ((D * (codes.length * (n * n)) + pn.2 : ℕ) : ℤ) <
        ((sumAllGrids n grids 0 + pn.1 + D * (ub + 1) : ℕ) : ℤ) := by
      exact_mod_cast hineq_nat'
    push_cast at hcast ⊢
    linarith
  rw [hsumW, hcard_dirs] at hmain
  rw [hcard_dirs] at hpn
  have hmain2 : (D : ℤ) * (moves dirs.toFinset n S : ℤ) < (D : ℤ) * ((ub : ℤ) + 1) := by
    linarith
  have hDpos : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hD
  have hlt : (moves dirs.toFinset n S : ℤ) < (ub : ℤ) + 1 := by nlinarith
  dsimp only [dirs] at hlt
  omega

lemma checkTree_sound (n : ℕ) (codes : List (ℕ × ℕ)) (ub : ℕ)
    (hnd : (codes.map dirOfCode).Nodup)
    (hvc : ∀ cd ∈ codes, ValidCode cd)
    (f0 f1 : List (ℕ × ℕ)) (t : CertTree)
    (hchk : checkTree n codes ub f0 f1 t = true)
    (S : Finset (ℤ × ℤ)) (hS : S ⊆ board n)
    (hf0 : ∀ p ∈ f0, ((p.1 : ℤ), (p.2 : ℤ)) ∉ S)
    (hf1 : ∀ p ∈ f1, ((p.1 : ℤ), (p.2 : ℤ)) ∈ S) :
    moves (codes.map dirOfCode).toFinset n S ≤ ub := by
  induction t generalizing f0 f1 with
  | leaf D grids =>
    exact checkLeaf_sound n codes ub hnd hvc f0 f1 D grids hchk S hS hf0 hf1
  | branch r c t0 t1 ih0 ih1 =>
    unfold checkTree at hchk
    rw [Bool.and_eq_true] at hchk
    by_cases hmem : ((r : ℤ), (c : ℤ)) ∈ S
    · refine ih1 f0 ((r, c) :: f1) hchk.2 hf0 ?_
      intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact hmem
      · exact hf1 p hp'
    · refine ih0 ((r, c) :: f0) f1 hchk.1 ?_ hf1
      intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact hmem
      · exact hf0 p hp'

lemma certTree_upper (n : ℕ) (codes : List (ℕ × ℕ)) (ub : ℕ) (t : CertTree)
    (hnd : (codes.map dirOfCode).Nodup)
    (hvc : ∀ cd ∈ codes, ValidCode cd)
    (hchk : checkTree n codes ub [] [] t = true) :
    maxMoves (codes.map dirOfCode).toFinset n ≤ ub := by
  unfold maxMoves
  refine Finset.sup_le (fun S hS => ?_)
  exact checkTree_sound n codes ub hnd hvc [] [] t hchk S (Finset.mem_powerset.mp hS)
    (by simp) (by simp)

def cert_B_2 : CertTree :=
  CertTree.leaf 1 [
    [[1, 1], [1, 1]],
    [[1, 1], [1, 1]],
    [[1, 0], [1, 1]],
    [[0, 1], [1, 1]]
  ]

def cert_B_3 : CertTree :=
  CertTree.leaf 1 [
    [[1, 1, 1], [1, 1, 1], [1, 1, 0]],
    [[1, 1, 1], [0, 1, 1], [0, 0, 1]],
    [[1, 0, 0], [1, 1, 0], [1, 1, 1]],
    [[0, 1, 1], [1, 1, 1], [1, 1, 1]]
  ]

def cert_B_4 : CertTree :=
  CertTree.leaf 1 [
    [[0, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 0], [1, 1, 0, 0]],
    [[1, 1, 1, 1], [1, 1, 0, 1], [0, 1, 1, 1], [0, 0, 1, 1]],
    [[1, 0, 0, 0], [1, 1, 1, 0], [1, 0, 1, 0], [1, 1, 1, 1]],
    [[0, 0, 0, 1], [0, 0, 1, 1], [0, 1, 1, 1], [1, 1, 1, 1]]
  ]

def cert_B_5 : CertTree :=
  CertTree.leaf 1 [
    [[1, 1, 1, 1, 1], [1, 0, 1, 1, 0], [1, 1, 0, 0, 0], [1, 1, 0, 1, 0], [1, 0, 0, 0, 0]],
    [[1, 1, 1, 1, 1], [1, 1, 1, 0, 1], [0, 1, 0, 1, 1], [0, 1, 1, 1, 1], [0, 0, 0, 1, 1]],
    [[1, 0, 0, 0, 0], [1, 1, 1, 0, 0], [1, 1, 0, 1, 0], [1, 1, 1, 1, 0], [1, 1, 1, 1, 1]],
    [[0, 0, 0, 0, 1], [0, 0, 0, 1, 1], [0, 0, 1, 1, 1], [0, 1, 1, 0, 1], [1, 1, 1, 1, 1]]
  ]

def cert_Q_2 : CertTree :=
  CertTree.branch 0 0
    (
    CertTree.leaf 2 [
      [[2, 2], [2, 2]],
      [[2, 2], [1, 2]],
      [[2, 0], [2, 2]],
      [[2, 2], [2, 2]],
      [[2, 2], [2, 1]],
      [[2, 0], [2, 2]],
      [[2, 2], [2, 1]],
      [[2, 2], [0, 2]]
    ]
    )
    (
    CertTree.leaf 2 [
      [[0, 2], [2, 0]],
      [[0, 2], [2, 2]],
      [[0, 1], [2, 2]],
      [[0, 2], [2, 2]],
      [[0, 2], [0, 2]],
      [[0, 1], [2, 2]],
      [[0, 0], [2, 2]],
      [[0, 2], [1, 2]]
    ]
    )

def cert_Q_3 : CertTree :=
  CertTree.branch 1 1
    (
    CertTree.branch 0 1
      (
      CertTree.branch 0 0
        (
        CertTree.leaf 1 [
          [[1, 1, 1], [1, 1, 1], [1, 0, 1]],
          [[1, 1, 1], [1, 1, 1], [0, 1, 1]],
          [[1, 1, 0], [1, 1, 1], [1, 1, 1]],
          [[1, 1, 1], [0, 1, 1], [1, 1, 1]],
          [[1, 1, 1], [1, 1, 0], [1, 1, 0]],
          [[0, 0, 0], [0, 1, 0], [1, 1, 1]],
          [[1, 1, 1], [1, 1, 0], [1, 1, 0]],
          [[0, 1, 1], [0, 1, 1], [0, 0, 1]]
        ]
        )
        (
        CertTree.leaf 2 [
          [[0, 2, 2], [2, 0, 2], [2, 1, 0]],
          [[0, 2, 2], [2, 2, 2], [2, 1, 2]],
          [[0, 2, 0], [2, 2, 0], [2, 2, 2]],
          [[0, 2, 2], [0, 2, 2], [2, 2, 2]],
          [[0, 2, 2], [0, 2, 0], [0, 2, 0]],
          [[0, 2, 0], [2, 2, 2], [2, 2, 2]],
          [[0, 0, 0], [2, 2, 1], [2, 0, 0]],
          [[0, 2, 2], [0, 2, 2], [0, 2, 2]]
        ]
        )
      )
      (
      CertTree.branch 0 0
        (
        CertTree.leaf 2 [
          [[2, 0, 2], [2, 2, 0], [2, 2, 2]],
          [[2, 0, 2], [0, 2, 2], [2, 2, 2]],
          [[2, 0, 0], [2, 2, 1], [2, 2, 2]],
          [[2, 0, 2], [1, 2, 2], [2, 2, 2]],
          [[2, 0, 2], [2, 0, 2], [0, 0, 0]],
          [[0, 0, 0], [0, 2, 0], [2, 2, 2]],
          [[2, 0, 0], [2, 2, 2], [2, 2, 0]],
          [[0, 0, 2], [1, 2, 2], [0, 0, 2]]
        ]
        )
        (
        CertTree.leaf 1 [
          [[0, 0, 1], [1, 0, 0], [1, 1, 0]],
          [[0, 0, 1], [0, 1, 1], [1, 1, 1]],
          [[0, 0, 0], [1, 1, 0], [1, 1, 1]],
          [[0, 0, 1], [1, 1, 1], [1, 1, 1]],
          [[0, 0, 1], [0, 0, 1], [0, 0, 0]],
          [[0, 0, 0], [1, 1, 1], [1, 1, 1]],
          [[0, 0, 0], [1, 1, 1], [1, 0, 0]],
          [[0, 0, 1], [0, 1, 1], [0, 1, 1]]
        ]
        )
      )
    )
    (
    CertTree.leaf 2 [
      [[2, 2, 2], [2, 0, 2], [2, 2, 0]],
      [[2, 2, 2], [1, 0, 2], [0, 1, 2]],
      [[2, 0, 0], [2, 0, 0], [2, 2, 2]],
      [[0, 2, 2], [2, 0, 2], [2, 2, 2]],
      [[2, 2, 2], [2, 0, 2], [1, 0, 1]],
      [[0, 0, 0], [2, 0, 2], [2, 2, 2]],
      [[2, 2, 1], [2, 0, 0], [2, 2, 1]],
      [[0, 2, 2], [0, 0, 2], [0, 2, 2]]
    ]
    )

def cert_Q_4 : CertTree :=
  CertTree.branch 1 2
    (
    CertTree.branch 2 1
      (
      CertTree.branch 1 1
        (
        CertTree.branch 2 2
          (
          CertTree.branch 0 0
            (
            CertTree.leaf 1 [
              [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 0], [1, 1, 1, 1]],
              [[1, 1, 1, 1], [0, 1, 1, 1], [0, 1, 1, 1], [0, 0, 1, 1]],
              [[1, 0, 0, 0], [1, 1, 1, 0], [1, 1, 1, 0], [1, 1, 1, 1]],
              [[0, 0, 0, 1], [0, 1, 1, 1], [0, 1, 1, 1], [1, 1, 1, 1]],
              [[1, 1, 1, 1], [1, 1, 1, 1], [0, 1, 1, 0], [0, 0, 0, 0]],
              [[0, 0, 0, 0], [0, 1, 1, 0], [0, 1, 1, 0], [1, 1, 1, 1]],
              [[1, 1, 1, 0], [1, 1, 1, 0], [1, 1, 1, 1], [1, 1, 0, 0]],
              [[0, 0, 0, 1], [0, 1, 1, 1], [0, 1, 1, 1], [0, 0, 0, 1]]
            ]
            )
            (
            CertTree.leaf 2 [
              [[0, 2, 2, 2], [2, 0, 2, 1], [2, 2, 0, 2], [2, 2, 0, 0]],
              [[0, 2, 2, 2], [1, 2, 2, 2], [0, 2, 2, 2], [2, 0, 0, 2]],
              [[0, 0, 0, 0], [2, 2, 2, 0], [2, 2, 2, 0], [2, 2, 2, 2]],
              [[0, 1, 0, 2], [0, 2, 2, 2], [2, 2, 2, 2], [2, 2, 2, 2]],
              [[0, 2, 2, 2], [0, 2, 2, 0], [0, 2, 2, 0], [0, 0, 2, 0]],
              [[0, 0, 1, 0], [0, 2, 2, 0], [0, 2, 2, 1], [2, 2, 2, 2]],
              [[0, 0, 0, 0], [2, 2, 2, 2], [2, 2, 2, 0], [2, 0, 0, 0]],
              [[0, 0, 0, 2], [1, 2, 2, 2], [0, 2, 2, 2], [0, 0, 1, 2]]
            ]
            )
          )
          (
          CertTree.leaf 1 [
            [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 0, 1], [1, 1, 0, 0]],
            [[1, 1, 1, 1], [0, 1, 1, 1], [0, 1, 0, 1], [0, 0, 1, 1]],
            [[1, 0, 0, 0], [1, 1, 1, 0], [1, 1, 0, 1], [1, 1, 1, 1]],
            [[0, 0, 1, 1], [0, 0, 1, 1], [1, 1, 0, 1], [1, 1, 1, 1]],
            [[1, 1, 1, 1], [1, 1, 1, 0], [0, 1, 0, 0], [0, 0, 0, 0]],
            [[0, 0, 0, 0], [0, 1, 0, 0], [1, 1, 0, 1], [1, 1, 1, 1]],
            [[1, 1, 0, 0], [1, 1, 1, 1], [1, 1, 0, 0], [1, 0, 0, 0]],
            [[0, 0, 1, 1], [0, 1, 1, 1], [0, 0, 0, 1], [0, 1, 1, 1]]
          ]
          )
        )
        (
        CertTree.leaf 2 [
          [[2, 2, 2, 2], [2, 0, 2, 2], [2, 2, 0, 2], [2, 2, 2, 0]],
          [[2, 2, 2, 2], [2, 0, 2, 2], [0, 2, 2, 2], [0, 1, 0, 2]],
          [[2, 0, 0, 0], [2, 0, 2, 0], [2, 2, 2, 0], [2, 2, 2, 2]],
          [[0, 2, 2, 2], [2, 0, 2, 2], [2, 2, 2, 2], [2, 2, 2, 2]],
          [[2, 2, 2, 2], [2, 0, 2, 1], [1, 0, 2, 0], [0, 0, 0, 0]],
          [[0, 0, 0, 0], [0, 0, 0, 0], [1, 2, 2, 2], [2, 2, 2, 2]],
          [[2, 2, 1, 0], [2, 0, 0, 0], [2, 2, 2, 0], [2, 1, 0, 0]],
          [[0, 0, 1, 2], [0, 0, 2, 2], [0, 0, 2, 2], [0, 0, 2, 2]]
        ]
        )
      )
      (
      CertTree.leaf 2 [
        [[2, 2, 2, 2], [2, 2, 2, 1], [2, 0, 1, 1], [2, 2, 0, 0]],
        [[2, 2, 2, 2], [2, 2, 2, 2], [1, 0, 2, 2], [0, 1, 2, 2]],
        [[2, 2, 0, 0], [2, 2, 0, 0], [2, 0, 2, 1], [2, 2, 2, 2]],
        [[0, 0, 0, 2], [0, 0, 2, 2], [2, 0, 2, 2], [2, 2, 2, 2]],
        [[2, 2, 2, 2], [2, 2, 2, 2], [0, 0, 2, 0], [0, 0, 0, 0]],
        [[0, 0, 0, 0], [1, 0, 2, 0], [2, 0, 2, 2], [2, 2, 2, 2]],
        [[2, 2, 0, 0], [2, 2, 2, 0], [2, 0, 0, 0], [2, 2, 1, 0]],
        [[0, 0, 2, 2], [0, 2, 2, 2], [0, 0, 2, 2], [0, 0, 2, 2]]
      ]
      )
    )
    (
    CertTree.leaf 2 [
      [[2, 2, 2, 2], [2, 2, 0, 2], [2, 2, 1, 0], [2, 2, 0, 0]],
      [[2, 2, 2, 2], [2, 2, 0, 2], [1, 0, 2, 2], [0, 1, 2, 2]],
      [[2, 2, 0, 0], [2, 2, 0, 0], [2, 2, 2, 2], [2, 2, 2, 2]],
      [[0, 0, 2, 2], [0, 1, 0, 2], [0, 2, 2, 2], [2, 2, 2, 2]],
      [[2, 2, 2, 2], [2, 2, 0, 2], [0, 2, 0, 1], [0, 0, 0, 0]],
      [[0, 0, 0, 0], [0, 1, 0, 0], [2, 2, 2, 1], [2, 2, 2, 2]],
      [[2, 1, 0, 0], [2, 2, 0, 0], [2, 2, 1, 0], [2, 2, 0, 0]],
      [[0, 1, 2, 2], [0, 0, 0, 2], [0, 2, 2, 2], [0, 0, 2, 2]]
    ]
    )

def cert_Q_5 : CertTree :=
  CertTree.branch 0 1
    (
    CertTree.branch 3 4
      (
      CertTree.branch 1 2
        (
        CertTree.branch 0 3
          (
          CertTree.leaf 3 [
            [[3, 3, 3, 3, 3], [3, 3, 3, 3, 3], [3, 3, 3, 3, 1], [3, 3, 0, 0, 3], [3, 3, 3, 0, 0]],
            [[3, 3, 3, 3, 3], [3, 2, 3, 3, 3], [0, 3, 1, 0, 3], [3, 0, 0, 3, 3], [0, 0, 1, 3, 3]],
            [[3, 3, 0, 0, 0], [3, 3, 0, 0, 0], [3, 3, 3, 0, 0], [3, 3, 3, 3, 3], [3, 3, 3, 3, 3]],
            [[0, 3, 0, 3, 3], [0, 0, 3, 3, 3], [0, 3, 2, 3, 3], [3, 2, 3, 3, 3], [3, 3, 3, 3, 3]],
            [[3, 3, 3, 3, 3], [0, 3, 3, 3, 2], [0, 3, 3, 3, 0], [0, 0, 3, 0, 0], [0, 0, 0, 0, 0]],
            [[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 3, 0, 1], [0, 3, 3, 3, 3], [3, 3, 3, 3, 3]],
            [[3, 3, 0, 0, 0], [3, 3, 3, 0, 0], [3, 3, 3, 0, 0], [3, 3, 0, 0, 0], [3, 3, 0, 0, 0]],
            [[0, 0, 0, 3, 3], [0, 1, 3, 3, 3], [0, 0, 3, 3, 3], [0, 3, 3, 3, 3], [0, 0, 0, 0, 3]]
          ]
          )
          (
          CertTree.leaf 2 [
            [[2, 2, 2, 0, 2], [2, 2, 2, 2, 0], [2, 2, 1, 2, 2], [2, 2, 0, 0, 2], [2, 2, 1, 0, 0]],
            [[2, 2, 2, 0, 2], [2, 0, 0, 2, 2], [0, 0, 2, 2, 2], [0, 0, 0, 2, 2], [0, 0, 1, 2, 2]],
            [[2, 2, 0, 0, 0], [2, 2, 2, 0, 0], [2, 2, 2, 0, 0], [2, 2, 2, 2, 2], [2, 2, 2, 2, 2]],
            [[0, 2, 0, 0, 2], [0, 0, 2, 2, 2], [0, 2, 1, 2, 2], [2, 2, 2, 2, 2], [2, 2, 2, 2, 2]],
            [[2, 2, 2, 0, 2], [0, 2, 2, 0, 2], [0, 2, 2, 0, 0], [0, 1, 1, 0, 0], [0, 0, 0, 0, 0]],
            [[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 2, 0, 1], [0, 2, 2, 2, 2], [2, 2, 2, 2, 2]],
            [[2, 2, 1, 0, 0], [2, 2, 2, 0, 0], [2, 2, 2, 1, 0], [2, 2, 0, 0, 0], [2, 2, 0, 0, 0]],
            [[0, 0, 0, 0, 2], [0, 2, 2, 2, 2], [0, 0, 1, 2, 2], [0, 2, 2, 2, 2], [0, 0, 0, 0, 2]]
          ]
          )
        )
        (
        CertTree.leaf 2 [
          [[2, 2, 2, 2, 2], [2, 2, 0, 2, 2], [2, 2, 0, 0, 2], [2, 2, 2, 0, 0], [2, 2, 0, 0, 0]],
          [[2, 2, 2, 2, 2], [2, 2, 0, 2, 2], [2, 0, 2, 2, 2], [0, 0, 2, 1, 2], [0, 0, 0, 2, 2]],
          [[2, 2, 0, 0, 0], [2, 2, 0, 0, 0], [2, 2, 2, 1, 0], [2, 2, 2, 2, 2], [2, 2, 2, 2, 2]],
          [[0, 0, 0, 2, 2], [0, 0, 0, 2, 2], [0, 0, 2, 2, 2], [2, 2, 2, 2, 2], [2, 2, 2, 2, 2]],
          [[2, 2, 2, 2, 2], [0, 2, 0, 2, 0], [0, 2, 0, 2, 0], [0, 2, 0, 0, 0], [0, 0, 0, 0, 0]],
          [[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 1, 2, 2, 0], [2, 2, 2, 2, 2], [2, 2, 2, 2, 2]],
          [[2, 2, 2, 0, 0], [2, 2, 0, 0, 0], [2, 2, 2, 0, 0], [2, 2, 0, 0, 0], [2, 0, 0, 0, 0]],
          [[0, 0, 0, 2, 2], [0, 0, 0, 2, 2], [0, 1, 2, 2, 2], [0, 1, 2, 2, 2], [0, 0, 0, 0, 2]]
        ]
        )
      )
      (
      CertTree.branch 3 0
        (
        CertTree.branch 0 3
          (
          CertTree.leaf 3 [
            [[3, 3, 3, 3, 3], [3, 3, 3, 3, 3], [3, 3, 2, 3, 2], [3, 3, 0, 0, 0], [3, 3, 2, 0, 0]],
            [[3, 3, 3, 3, 3], [3, 3, 3, 3, 3], [1, 3, 2, 3, 3], [3, 0, 2, 3, 0], [0, 0, 1, 0, 3]],
            [[3, 3, 0, 0, 0], [3, 3, 1, 0, 0], [3, 3, 2, 2, 0], [3, 3, 3, 3, 0], [3, 3, 3, 3, 3]],
            [[0, 0, 0, 3, 3], [0, 0, 0, 3, 3], [0, 2, 3, 0, 3], [3, 3, 3, 3, 0], [3, 3, 3, 3, 3]],
            [[3, 3, 3, 3, 3], [1, 3, 3, 3, 1], [0, 3, 3, 3, 0], [0, 0, 0, 1, 0], [0, 0, 0, 1, 0]],
            [[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 3, 3, 0], [3, 3, 3, 3, 0], [3, 3, 3, 3, 3]],
            [[3, 3, 0, 0, 0], [3, 3, 2, 0, 0], [3, 3, 3, 0, 0], [3, 3, 3, 3, 0], [3, 1, 0, 0, 0]],
            [[0, 0, 0, 3, 3], [0, 0, 0, 3, 3], [0, 0, 3, 3, 3], [0, 0, 0, 0, 0], [0, 0, 0, 3, 3]]
          ]
          )
          (
          CertTree.leaf 2 [
            [[2, 2, 2, 0, 2], [2, 2, 2, 2, 0], [2, 2, 0, 2, 1], [2, 2, 0, 0, 0], [2, 2, 0, 0, 0]],
            [[2, 2, 2, 0, 2], [2, 2, 0, 2, 2], [0, 0, 2, 2, 2], [0, 0, 1, 2, 0], [0, 0, 0, 0, 2]],
            [[2, 2, 0, 0, 0], [2, 2, 2, 0, 0], [2, 2, 0, 1, 0], [2, 2, 2, 2, 0], [2, 2, 2, 2, 2]],
            [[0, 0, 0, 0, 2], [0, 0, 0, 2, 2], [0, 0, 2, 0, 2], [2, 2, 2, 2, 0], [2, 2, 2, 2, 2]],
            [[2, 2, 2, 0, 2], [1, 2, 2, 0, 2], [0, 2, 2, 0, 0], [0, 2, 0, 0, 0], [0, 0, 0, 0, 0]],
            [[0, 0, 0, 0, 0], [0, 0, 2, 2, 0], [1, 0, 2, 2, 0], [2, 2, 2, 2, 0], [2, 2, 2, 2, 2]],
            [[2, 2, 1, 0, 0], [2, 2, 1, 0, 0], [2, 2, 2, 1, 0], [2, 2, 2, 2, 0], [2, 1, 0, 0, 0]],
            [[0, 0, 0, 0, 2], [0, 1, 2, 2, 2], [0, 1, 2, 2, 2], [0, 0, 0, 0, 0], [0, 0, 0, 2, 2]]
          ]
          )
        )
        (
        CertTree.leaf 16 [
          [[16, 16, 16, 16, 16], [16, 16, 16, 16, 13], [16, 16, 0, 16, 0], [0, 16, 4, 10, 0], [16, 0, 14, 0, 0]],
          [[16, 16, 16, 16, 16], [16, 16, 16, 16, 16], [0, 10, 16, 16, 16], [0, 2, 16, 16, 0], [0, 0, 16, 0, 16]],
          [[16, 16, 0, 0, 0], [16, 16, 0, 0, 0], [16, 0, 16, 16, 0], [0, 16, 16, 16, 0], [16, 16, 16, 16, 16]],
          [[0, 0, 0, 0, 16], [0, 0, 0, 16, 16], [0, 16, 16, 0, 16], [0, 16, 16, 16, 0], [16, 16, 16, 16, 16]],
          [[16, 16, 16, 16, 16], [6, 16, 16, 16, 3], [0, 16, 16, 8, 0], [0, 16, 16, 6, 0], [0, 0, 0, 0, 0]],
          [[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 16, 2, 16, 0], [0, 16, 16, 16, 0], [16, 16, 16, 16, 16]],
          [[16, 16, 0, 0, 0], [16, 16, 6, 0, 0], [16, 16, 16, 2, 0], [0, 0, 0, 0, 0], [16, 16, 0, 0, 0]],
          [[0, 0, 0, 11, 16], [0, 0, 16, 16, 16], [0, 0, 16, 16, 16], [0, 0, 0, 0, 0], [0, 0, 0, 16, 16]]
        ]
        )
      )
    )
    (
    CertTree.branch 1 3
      (
      CertTree.branch 3 1
        (
        CertTree.branch 4 3
          (
          CertTree.branch 0 2
            (
            CertTree.leaf 2 [
              [[2, 0, 2, 2, 2], [2, 2, 0, 2, 2], [2, 2, 2, 0, 2], [2, 2, 1, 0, 0], [2, 2, 1, 2, 0]],
              [[2, 0, 2, 2, 2], [0, 2, 2, 2, 2], [2, 0, 2, 2, 2], [0, 2, 0, 2, 2], [0, 0, 0, 2, 2]],
              [[2, 0, 0, 0, 0], [2, 2, 1, 2, 0], [2, 2, 2, 0, 0], [2, 2, 2, 2, 2], [2, 2, 2, 2, 2]],
              [[0, 0, 2, 0, 2], [0, 0, 2, 2, 2], [0, 2, 0, 2, 2], [1, 2, 2, 2, 2], [2, 2, 2, 2, 2]],
              [[2, 0, 2, 2, 2], [2, 0, 2, 2, 0], [0, 0, 2, 2, 0], [0, 0, 2, 0, 0], [0, 0, 0, 2, 0]],
              [[0, 0, 0, 0, 0], [0, 1, 0, 2, 0], [0, 2, 1, 2, 0], [0, 2, 2, 2, 0], [2, 2, 2, 2, 2]],
              [[2, 0, 0, 0, 0], [2, 2, 0, 1, 0], [2, 2, 1, 0, 0], [2, 2, 2, 0, 0], [2, 0, 0, 0, 0]],
              [[0, 0, 0, 0, 2], [0, 2, 2, 2, 2], [0, 0, 0, 2, 2], [0, 0, 0, 2, 2], [0, 0, 2, 2, 2]]
            ]
            )
            (
            CertTree.leaf 3 [
              [[3, 0, 0, 3, 3], [3, 3, 0, 0, 3], [3, 3, 3, 0, 0], [3, 3, 0, 0, 0], [3, 1, 3, 0, 0]],
              [[3, 0, 0, 3, 3], [0, 0, 3, 3, 3], [0, 3, 3, 3, 3], [0, 3, 0, 3, 3], [0, 0, 1, 3, 3]],
              [[3, 0, 0, 0, 0], [3, 3, 3, 3, 0], [3, 2, 3, 2, 0], [3, 3, 3, 0, 3], [3, 3, 3, 3, 3]],
              [[0, 0, 0, 0, 3], [0, 0, 3, 3, 3], [2, 3, 2, 1, 3], [0, 3, 3, 3, 3], [3, 3, 3, 3, 3]],
              [[3, 0, 0, 3, 3], [3, 0, 0, 3, 0], [0, 0, 0, 3, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]],
              [[0, 0, 0, 0, 0], [0, 3, 0, 3, 0], [0, 3, 3, 3, 1], [0, 3, 3, 3, 0], [3, 3, 3, 3, 3]],
              [[3, 0, 0, 0, 0], [3, 3, 3, 3, 0], [3, 3, 1, 0, 0], [3, 3, 3, 3, 0], [3, 0, 0, 0, 0]],
              [[0, 0, 0, 0, 3], [0, 3, 3, 3, 3], [0, 0, 3, 3, 3], [0, 0, 1, 3, 3], [0, 0, 0, 3, 3]]
            ]
            )
          )
          (
          CertTree.leaf 4 [
            [[4, 0, 4, 4, 4], [4, 4, 0, 4, 1], [4, 4, 4, 0, 4], [4, 4, 3, 0, 0], [4, 1, 4, 0, 0]],
            [[4, 0, 4, 4, 4], [0, 4, 4, 4, 4], [0, 3, 4, 4, 4], [0, 4, 4, 4, 4], [0, 0, 0, 0, 4]],
            [[4, 0, 0, 0, 0], [4, 4, 4, 4, 0], [4, 4, 4, 3, 0], [4, 4, 4, 4, 0], [4, 4, 4, 0, 4]],
            [[0, 0, 2, 0, 4], [0, 0, 3, 4, 4], [2, 0, 4, 4, 4], [0, 4, 0, 4, 4], [4, 4, 4, 0, 4]],
            [[4, 0, 4, 4, 4], [4, 0, 4, 4, 0], [0, 0, 2, 4, 0], [0, 0, 0, 4, 0], [0, 0, 0, 0, 0]],
            [[0, 0, 0, 0, 0], [0, 4, 0, 0, 0], [0, 4, 2, 0, 0], [0, 4, 4, 0, 4], [4, 4, 4, 0, 4]],
            [[4, 0, 0, 0, 0], [4, 4, 1, 4, 0], [4, 4, 2, 0, 0], [4, 4, 4, 3, 0], [4, 0, 0, 0, 0]],
            [[0, 0, 0, 0, 4], [0, 3, 4, 4, 4], [0, 0, 2, 4, 4], [0, 1, 4, 4, 4], [0, 0, 0, 0, 4]]
          ]
          )
        )
        (
        CertTree.leaf 2 [
          [[2, 0, 2, 2, 2], [2, 2, 0, 2, 2], [2, 2, 2, 0, 2], [2, 0, 2, 0, 0], [2, 2, 0, 0, 0]],
          [[2, 0, 2, 2, 2], [0, 2, 2, 2, 2], [2, 0, 2, 2, 2], [0, 0, 0, 2, 2], [0, 0, 0, 1, 2]],
          [[2, 0, 0, 0, 0], [2, 2, 2, 0, 0], [2, 2, 0, 0, 0], [2, 0, 2, 2, 0], [2, 2, 2, 2, 2]],
          [[0, 0, 0, 0, 2], [0, 0, 2, 2, 2], [0, 2, 2, 2, 2], [2, 0, 2, 2, 2], [2, 2, 2, 2, 2]],
          [[2, 0, 2, 2, 2], [2, 0, 2, 2, 0], [0, 0, 0, 2, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]],
          [[0, 0, 0, 0, 0], [0, 0, 2, 0, 0], [0, 0, 2, 2, 0], [2, 0, 2, 2, 1], [2, 2, 2, 2, 2]],
          [[2, 0, 0, 0, 0], [2, 2, 0, 2, 0], [2, 2, 2, 2, 0], [2, 0, 0, 0, 0], [2, 2, 2, 0, 0]],
          [[0, 0, 0, 2, 2], [0, 2, 2, 2, 2], [0, 0, 2, 2, 2], [0, 0, 2, 2, 2], [0, 0, 0, 1, 2]]
        ]
        )
      )
      (
      CertTree.leaf 2 [
        [[2, 0, 2, 2, 2], [2, 2, 0, 0, 2], [2, 2, 2, 0, 0], [2, 2, 2, 0, 0], [2, 1, 0, 0, 0]],
        [[2, 0, 2, 2, 2], [0, 2, 2, 0, 2], [2, 2, 0, 2, 2], [0, 0, 1, 2, 2], [0, 0, 1, 2, 2]],
        [[2, 0, 1, 0, 0], [2, 2, 2, 0, 0], [2, 2, 2, 2, 0], [2, 2, 2, 2, 1], [2, 2, 2, 2, 2]],
        [[0, 0, 0, 2, 2], [0, 1, 2, 0, 2], [0, 0, 2, 2, 2], [0, 2, 2, 2, 2], [2, 2, 2, 2, 2]],
        [[2, 0, 2, 2, 2], [2, 0, 2, 0, 2], [0, 0, 2, 0, 2], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]],
        [[0, 0, 0, 0, 0], [0, 0, 2, 0, 0], [0, 2, 1, 2, 0], [1, 2, 2, 2, 1], [2, 2, 2, 2, 2]],
        [[2, 0, 0, 0, 0], [2, 2, 2, 0, 0], [2, 2, 1, 0, 0], [2, 2, 2, 0, 0], [2, 1, 0, 0, 0]],
        [[0, 0, 0, 2, 2], [0, 0, 0, 0, 2], [0, 1, 2, 2, 2], [0, 0, 0, 2, 2], [0, 0, 0, 1, 2]]
      ]
      )
    )

def cert_Q_6 : CertTree :=
  CertTree.branch 5 4
    (
    CertTree.branch 0 1
      (
      CertTree.leaf 6 [
        [[6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 3], [6, 6, 6, 6, 0, 0], [6, 6, 4, 0, 6, 0], [6, 6, 6, 0, 0, 0], [6, 3, 0, 0, 0, 0]],
        [[6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6], [0, 0, 6, 6, 6, 6], [0, 0, 0, 6, 6, 6], [0, 0, 0, 4, 6, 6], [0, 0, 0, 0, 6, 6]],
        [[6, 6, 0, 0, 0, 0], [6, 6, 4, 0, 0, 0], [6, 6, 6, 0, 0, 0], [6, 6, 6, 6, 0, 0], [6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6]],
        [[0, 0, 0, 0, 0, 6], [0, 0, 0, 6, 6, 6], [0, 6, 0, 4, 6, 6], [0, 0, 6, 6, 6, 6], [0, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6]],
        [[6, 6, 6, 6, 6, 6], [0, 6, 6, 6, 6, 3], [0, 6, 6, 6, 6, 0], [0, 4, 6, 6, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]],
        [[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 6, 6, 4, 0], [0, 6, 6, 6, 6, 0], [3, 6, 6, 6, 6, 0], [6, 6, 6, 6, 6, 6]],
        [[6, 6, 0, 0, 0, 0], [6, 6, 2, 0, 0, 0], [6, 6, 6, 0, 0, 0], [6, 6, 2, 6, 0, 0], [6, 6, 6, 0, 0, 0], [6, 3, 0, 0, 0, 0]],
        [[0, 0, 0, 0, 3, 6], [0, 0, 0, 6, 6, 6], [0, 0, 6, 2, 6, 6], [0, 0, 0, 6, 6, 6], [0, 0, 0, 2, 6, 6], [0, 0, 0, 0, 6, 6]]
      ]
      )
      (
      CertTree.leaf 24 [
        [[24, 0, 24, 24, 24, 24], [24, 24, 0, 24, 24, 24], [24, 24, 24, 0, 0, 0], [24, 24, 24, 24, 0, 0], [24, 24, 24, 0, 0, 0], [24, 11, 0, 0, 0, 0]],
        [[24, 0, 24, 24, 24, 24], [0, 24, 24, 24, 24, 24], [0, 24, 24, 24, 24, 24], [0, 5, 19, 24, 24, 24], [0, 0, 0, 9, 24, 24], [0, 0, 0, 0, 24, 24]],
        [[24, 0, 0, 0, 0, 0], [24, 24, 24, 0, 0, 0], [24, 24, 24, 0, 1, 0], [24, 24, 24, 24, 20, 0], [24, 24, 24, 24, 17, 24], [24, 24, 24, 24, 24, 24]],
        [[0, 0, 0, 0, 4, 24], [0, 0, 0, 23, 24, 24], [0, 24, 0, 24, 24, 24], [0, 19, 24, 24, 17, 24], [0, 24, 24, 24, 24, 24], [24, 24, 24, 24, 24, 24]],
        [[24, 0, 24, 24, 24, 24], [0, 0, 24, 24, 24, 0], [0, 0, 24, 24, 9, 0], [0, 0, 24, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]],
        [[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 4, 12, 24, 0], [0, 24, 24, 24, 24, 0], [13, 24, 24, 24, 24, 0], [24, 24, 24, 24, 24, 24]],
        [[24, 0, 0, 0, 0, 0], [24, 24, 24, 24, 0, 0], [24, 24, 24, 0, 0, 0], [24, 24, 0, 24, 0, 0], [24, 24, 24, 0, 0, 0], [24, 11, 0, 0, 0, 0]],
        [[0, 0, 0, 0, 5, 24], [0, 0, 0, 20, 24, 24], [0, 0, 15, 24, 24, 24], [0, 0, 1, 24, 24, 24], [0, 0, 0, 7, 24, 24], [0, 0, 0, 0, 24, 24]]
      ]
      )
    )
    (
    CertTree.branch 4 0
      (
      CertTree.leaf 6 [
        [[6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 0], [6, 6, 6, 1, 0, 0], [6, 6, 4, 4, 0, 0], [6, 6, 0, 0, 0, 0]],
        [[6, 6, 6, 6, 6, 6], [2, 6, 6, 6, 6, 6], [0, 6, 6, 3, 6, 6], [0, 0, 6, 6, 6, 6], [0, 0, 0, 3, 6, 6], [0, 0, 0, 0, 0, 6]],
        [[6, 0, 0, 0, 0, 0], [6, 6, 0, 6, 0, 0], [6, 6, 6, 0, 0, 0], [6, 6, 6, 5, 6, 0], [6, 5, 6, 6, 6, 0], [6, 6, 6, 6, 0, 6]],
        [[0, 0, 0, 0, 0, 6], [0, 0, 6, 3, 6, 6], [0, 0, 6, 6, 6, 6], [0, 2, 0, 6, 6, 6], [6, 6, 6, 0, 6, 6], [6, 6, 6, 6, 0, 6]],
        [[6, 6, 6, 6, 6, 6], [0, 6, 6, 6, 6, 3], [0, 5, 6, 6, 6, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]],
        [[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 4, 0, 0], [0, 0, 6, 6, 0, 0], [6, 6, 6, 6, 0, 0], [6, 6, 6, 6, 0, 6]],
        [[6, 5, 0, 0, 0, 0], [6, 6, 6, 0, 0, 0], [6, 6, 6, 2, 0, 0], [6, 6, 6, 6, 0, 0], [6, 6, 6, 6, 1, 0], [6, 1, 0, 0, 0, 0]],
        [[0, 0, 0, 0, 0, 6], [0, 0, 0, 3, 6, 6], [0, 0, 3, 6, 6, 6], [0, 0, 3, 6, 6, 6], [0, 0, 0, 6, 6, 6], [0, 0, 0, 0, 0, 6]]
      ]
      )
      (
      CertTree.leaf 24 [
        [[24, 24, 24, 24, 24, 24], [24, 24, 24, 24, 24, 13], [24, 24, 24, 24, 11, 0], [24, 24, 24, 11, 21, 0], [0, 24, 24, 23, 0, 0], [24, 0, 0, 0, 0, 0]],
        [[24, 24, 24, 24, 24, 24], [1, 24, 24, 24, 24, 24], [0, 14, 24, 24, 24, 24], [0, 3, 6, 24, 24, 24], [0, 0, 0, 24, 24, 24], [0, 0, 0, 0, 0, 24]],
        [[24, 0, 0, 0, 0, 0], [24, 24, 0, 0, 0, 0], [24, 24, 0, 24, 1, 0], [24, 0, 24, 24, 24, 0], [0, 24, 24, 24, 24, 0], [24, 24, 24, 24, 0, 24]],
        [[0, 0, 0, 0, 0, 24], [0, 0, 0, 24, 15, 24], [0, 0, 24, 24, 24, 24], [0, 23, 0, 24, 24, 24], [0, 24, 24, 0, 24, 24], [24, 24, 24, 24, 0, 24]],
        [[24, 24, 24, 24, 24, 24], [0, 24, 24, 24, 24, 11], [0, 13, 24, 24, 24, 0], [0, 0, 13, 10, 3, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]],
        [[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 23, 0, 1, 0, 0], [0, 24, 24, 24, 0, 0], [0, 24, 24, 24, 0, 0], [24, 24, 24, 24, 0, 24]],
        [[24, 13, 0, 0, 0, 0], [24, 24, 24, 0, 0, 0], [24, 24, 24, 0, 0, 0], [24, 24, 24, 24, 0, 0], [0, 0, 0, 0, 0, 0], [24, 0, 0, 0, 0, 0]],
        [[0, 0, 0, 0, 6, 24], [0, 0, 0, 24, 24, 24], [0, 0, 24, 9, 24, 24], [0, 0, 6, 18, 24, 24], [0, 1, 23, 24, 24, 24], [0, 0, 0, 0, 0, 24]]
      ]
      )
    )

def cert_Q_7 : CertTree :=
  CertTree.leaf 5 [
    [[5, 5, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 1, 0], [5, 5, 5, 5, 3, 1, 0], [5, 5, 5, 5, 5, 5, 0], [5, 5, 5, 4, 0, 0, 0], [5, 4, 2, 0, 0, 0, 0], [5, 0, 0, 0, 0, 0, 0]],
    [[5, 5, 5, 5, 5, 5, 5], [0, 2, 5, 5, 5, 5, 5], [0, 3, 5, 5, 5, 5, 5], [0, 5, 5, 0, 5, 5, 5], [0, 0, 5, 5, 5, 5, 5], [0, 0, 1, 0, 2, 5, 5], [0, 0, 0, 0, 0, 0, 5]],
    [[5, 0, 0, 0, 0, 0, 0], [5, 2, 0, 0, 1, 0, 0], [5, 5, 5, 5, 5, 0, 0], [5, 5, 5, 0, 5, 5, 0], [5, 5, 5, 5, 5, 0, 0], [5, 5, 5, 1, 5, 0, 0], [5, 5, 5, 5, 5, 5, 5]],
    [[0, 0, 0, 0, 0, 0, 5], [0, 0, 0, 0, 5, 5, 5], [0, 0, 0, 5, 4, 3, 5], [0, 2, 5, 5, 5, 5, 5], [0, 1, 5, 5, 5, 5, 5], [0, 2, 5, 5, 5, 5, 5], [5, 5, 5, 5, 5, 5, 5]],
    [[5, 5, 5, 5, 5, 5, 5], [0, 5, 5, 5, 5, 5, 0], [0, 5, 5, 5, 4, 5, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0]],
    [[0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 4, 0, 0], [0, 0, 2, 4, 0, 1, 0], [0, 5, 5, 5, 4, 5, 0], [0, 5, 5, 5, 5, 4, 0], [5, 5, 5, 5, 5, 5, 5]],
    [[5, 0, 0, 0, 0, 0, 0], [5, 5, 5, 1, 0, 0, 0], [5, 5, 5, 3, 0, 0, 0], [5, 5, 5, 3, 0, 0, 0], [5, 5, 5, 0, 0, 1, 0], [5, 5, 1, 3, 0, 0, 0], [5, 0, 0, 0, 0, 0, 0]],
    [[0, 0, 0, 0, 0, 0, 5], [0, 0, 0, 0, 4, 5, 5], [0, 0, 0, 0, 5, 5, 5], [0, 0, 0, 0, 5, 5, 5], [0, 0, 0, 1, 5, 5, 5], [0, 0, 0, 0, 5, 5, 5], [0, 0, 0, 0, 0, 0, 5]]
  ]

-- Section 6: Finite witnesses, certificate checks, and main assembly
-- (Appended after certs_lean.txt inside namespace A278212Proof)

lemma bishop_lower_2 : 2 ≤ a 2 := by
  have h := evalMovesAux_le_maxMoves 2 bishopCodes [(1, 0), (1, 1)]
    bishopCodes_nodup bishopCodes_valid rfl
  rw [bishopCodes_toFinset] at h
  exact h

lemma bishop_lower_3 : 8 ≤ a 3 := by
  have h := evalMovesAux_le_maxMoves 3 bishopCodes [(0, 0), (0, 2), (1, 0), (1, 2), (2, 0)]
    bishopCodes_nodup bishopCodes_valid rfl
  rw [bishopCodes_toFinset] at h
  exact h

lemma bishop_lower_4 : 20 ≤ a 4 := by
  have h := evalMovesAux_le_maxMoves 4 bishopCodes
    [(0, 0), (0, 3), (1, 0), (1, 3), (2, 0), (2, 3), (3, 0), (3, 3)]
    bishopCodes_nodup bishopCodes_valid rfl
  rw [bishopCodes_toFinset] at h
  exact h

lemma bishop_lower_5 : 38 ≤ a 5 := by
  have h := evalMovesAux_le_maxMoves 5 bishopCodes
    [(0, 0), (0, 2), (0, 3), (0, 4), (1, 0), (2, 3), (3, 0), (4, 0), (4, 2), (4, 3), (4, 4)]
    bishopCodes_nodup bishopCodes_valid rfl
  rw [bishopCodes_toFinset] at h
  exact h

lemma queen_lower_2 : 4 ≤ q 2 := by
  have h := evalMovesAux_le_maxMoves 2 queenCodes [(1, 0), (1, 1)]
    queenCodes_nodup queenCodes_valid rfl
  rw [queenCodes_toFinset] at h
  exact h

lemma queen_lower_3 : 17 ≤ q 3 := by
  have h := evalMovesAux_le_maxMoves 3 queenCodes [(0, 0), (0, 2), (1, 2), (2, 1)]
    queenCodes_nodup queenCodes_valid rfl
  rw [queenCodes_toFinset] at h
  exact h

lemma queen_lower_4 : 40 ≤ q 4 := by
  have h := evalMovesAux_le_maxMoves 4 queenCodes
    [(0, 0), (0, 2), (0, 3), (1, 0), (2, 3), (3, 1), (3, 3)]
    queenCodes_nodup queenCodes_valid rfl
  rw [queenCodes_toFinset] at h
  exact h

lemma queen_lower_5 : 76 ≤ q 5 := by
  have h := evalMovesAux_le_maxMoves 5 queenCodes
    [(0, 1), (0, 2), (0, 3), (1, 0), (1, 4), (2, 2), (3, 0), (3, 4), (4, 1), (4, 2), (4, 3)]
    queenCodes_nodup queenCodes_valid rfl
  rw [queenCodes_toFinset] at h
  exact h

lemma bishop_upper_2 : a 2 ≤ 2 := by
  have h := certTree_upper 2 bishopCodes 2 cert_B_2 bishopCodes_nodup bishopCodes_valid rfl
  rwa [bishopCodes_toFinset] at h

lemma bishop_upper_3 : a 3 ≤ 8 := by
  have h := certTree_upper 3 bishopCodes 8 cert_B_3 bishopCodes_nodup bishopCodes_valid rfl
  rwa [bishopCodes_toFinset] at h

lemma bishop_upper_4 : a 4 ≤ 20 := by
  have h := certTree_upper 4 bishopCodes 20 cert_B_4 bishopCodes_nodup bishopCodes_valid rfl
  rwa [bishopCodes_toFinset] at h

lemma bishop_upper_5 : a 5 ≤ 38 := by
  have h := certTree_upper 5 bishopCodes 38 cert_B_5 bishopCodes_nodup bishopCodes_valid rfl
  rwa [bishopCodes_toFinset] at h

lemma queen_upper_2 : q 2 ≤ 5 := by
  have h := certTree_upper 2 queenCodes 5 cert_Q_2 queenCodes_nodup queenCodes_valid rfl
  rwa [queenCodes_toFinset] at h

lemma queen_upper_3 : q 3 ≤ 17 := by
  have h := certTree_upper 3 queenCodes 17 cert_Q_3 queenCodes_nodup queenCodes_valid rfl
  rwa [queenCodes_toFinset] at h

lemma queen_upper_4 : q 4 ≤ 41 := by
  have h := certTree_upper 4 queenCodes 41 cert_Q_4 queenCodes_nodup queenCodes_valid rfl
  rwa [queenCodes_toFinset] at h

set_option maxRecDepth 20000 in
lemma queen_upper_5 : q 5 ≤ 77 := by
  have h := certTree_upper 5 queenCodes 77 cert_Q_5 queenCodes_nodup queenCodes_valid rfl
  rwa [queenCodes_toFinset] at h

set_option maxRecDepth 20000 in
lemma queen_upper_6 : q 6 ≤ 129 := by
  have h := certTree_upper 6 queenCodes 129 cert_Q_6 queenCodes_nodup queenCodes_valid rfl
  rwa [queenCodes_toFinset] at h

set_option maxRecDepth 20000 in
lemma queen_upper_7 : q 7 ≤ 200 := by
  have h := certTree_upper 7 queenCodes 200 cert_Q_7 queenCodes_nodup queenCodes_valid rfl
  rwa [queenCodes_toFinset] at h

lemma main_proof : ∀ n : ℕ, 1 ≤ n → a n = q n / 2 := by
  intro n hn
  by_cases h1 : n = 1
  · subst h1
    have ha : a 1 = 0 := maxMoves_one bishopDirs bishopDirs_valid
    have hq : q 1 = 0 := maxMoves_one queenDirs queenDirs_valid
    omega
  by_cases h2 : n = 2
  · subst h2
    have := bishop_lower_2; have := bishop_upper_2; have := queen_lower_2; have := queen_upper_2
    omega
  by_cases h3 : n = 3
  · subst h3
    have := bishop_lower_3; have := bishop_upper_3; have := queen_lower_3; have := queen_upper_3
    omega
  by_cases h4 : n = 4
  · subst h4
    have := bishop_lower_4; have := bishop_upper_4; have := queen_lower_4; have := queen_upper_4
    omega
  by_cases h5 : n = 5
  · subst h5
    have := bishop_lower_5; have := bishop_upper_5; have := queen_lower_5; have := queen_upper_5
    omega
  by_cases h6 : n = 6
  · subst h6
    have haL : 4 * ((6 - 2) * (6 - 2)) ≤ a 6 := by
      have := perim_moves_ge bishopDirs bishopDirs_valid 6 (by omega)
      rwa [bishopDirs_card] at this
    have haU : a 6 ≤ 4 * ((6 - 2) * (6 - 2)) := bishop_upper_ge6 6 (by omega)
    have hqL : 8 * ((6 - 2) * (6 - 2)) ≤ q 6 := by
      have := perim_moves_ge queenDirs queenDirs_valid 6 (by omega)
      rwa [queenDirs_card] at this
    have hqU : q 6 ≤ 129 := queen_upper_6
    omega
  by_cases h7 : n = 7
  · subst h7
    have haL : 4 * ((7 - 2) * (7 - 2)) ≤ a 7 := by
      have := perim_moves_ge bishopDirs bishopDirs_valid 7 (by omega)
      rwa [bishopDirs_card] at this
    have haU : a 7 ≤ 4 * ((7 - 2) * (7 - 2)) := bishop_upper_ge6 7 (by omega)
    have hqL : 8 * ((7 - 2) * (7 - 2)) ≤ q 7 := by
      have := perim_moves_ge queenDirs queenDirs_valid 7 (by omega)
      rwa [queenDirs_card] at this
    have hqU : q 7 ≤ 200 := queen_upper_7
    omega
  have hn8 : 8 ≤ n := by omega
  have haL : 4 * ((n - 2) * (n - 2)) ≤ a n := by
    have := perim_moves_ge bishopDirs bishopDirs_valid n (by omega)
    rwa [bishopDirs_card] at this
  have haU : a n ≤ 4 * ((n - 2) * (n - 2)) := bishop_upper_ge6 n (by omega)
  have hqL : 8 * ((n - 2) * (n - 2)) ≤ q n := by
    have := perim_moves_ge queenDirs queenDirs_valid n (by omega)
    rwa [queenDirs_card] at this
  have hqU : q n ≤ 8 * ((n - 2) * (n - 2)) := queen_upper_ge8 n hn8
  have ha : a n = 4 * ((n - 2) * (n - 2)) := le_antisymm haU haL
  have hq : q n = 8 * ((n - 2) * (n - 2)) := le_antisymm hqU hqL
  rw [ha, hq]
  omega

end A278212Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a278212.main :=
  A278212Proof.main_proof
