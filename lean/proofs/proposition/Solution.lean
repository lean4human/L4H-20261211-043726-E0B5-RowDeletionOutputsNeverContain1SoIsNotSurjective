import Target

private theorem one_not_mem_of_proper (S : Set ℕ) (hS : IsNumSemigroup S)
    (hproper : IsProper S) : 1 ∉ S := by
  intro h1
  apply hproper
  apply Set.eq_univ_of_forall
  intro n
  induction n with
  | zero => exact hS.1.1
  | succ n hn => exact hS.2 n hn 1 h1

private theorem one_missing (S : Set ℕ) (hS : IsNumSemigroup S)
    (hproper : IsProper S) : 1 ∉ phi S := by
  have h1 := one_not_mem_of_proper S hS hproper
  change ¬ (1 ∉ phiGaps S)
  rw [not_not]
  by_cases hp : 1 ∈ PF S
  · classical
    obtain ⟨b, hb⟩ := hS.1.2.bddAbove
    have hnext : b + 1 ∈ S := by
      by_contra h
      have hle := hb (show b + 1 ∈ Sᶜ from h)
      omega
    have hpos : ∃ k, k ∈ S ∧ 0 < k := ⟨b + 1, hnext, by omega⟩
    let m := Nat.find hpos
    have hm : m ∈ S ∧ 0 < m := Nat.find_spec hpos
    have hmin {k : ℕ} (hk : k ∈ S) (hkpos : 0 < k) : m ≤ k :=
      Nat.find_min' hpos ⟨hk, hkpos⟩
    have hm2 : 2 ≤ m := by
      by_contra h
      have heq : m = 1 := by omega
      exact h1 (heq ▸ hm.1)
    have htail (d : ℕ) : m + d ∈ S := by
      induction d with
      | zero => simpa using hm.1
      | succ d hd =>
        have hp' : ∀ s ∈ S, s ≠ 0 → 1 + s ∈ S := hp.2
        have heq : m + (d + 1) = 1 + (m + d) := by omega
        exact heq.symm ▸ hp' (m + d) hd (by omega)
    have hmem_of_ge {k : ℕ} (hk : m ≤ k) : k ∈ S := by
      have heq : m + (k - m) = k := by omega
      exact heq ▸ htail (k - m)
    have hgap (k : ℕ) : k ∉ S ↔ 0 < k ∧ k < m := by
      constructor
      · intro hk
        exact ⟨Nat.pos_of_ne_zero (fun h => hk (h.symm ▸ hS.1.1)),
          lt_of_not_ge (fun h => hk (hmem_of_ge h))⟩
      · rintro ⟨hkpos, hkm⟩ hk
        exact (Nat.not_le_of_gt hkm) (hmin hk hkpos)
    have hF : frob S = m - 1 := by
      change sSup (Sᶜ) = m - 1
      have hgreat : IsGreatest (Sᶜ) (m - 1) := by
        refine ⟨(hgap _).2 ⟨by omega, by omega⟩, ?_⟩
        intro k hk
        have hkm := ((hgap k).1 hk).2
        omega
      exact hgreat.isLUB.csSup_eq ⟨_, hgreat.1⟩
    have hcount : {d | d ∈ delSet S ∧ d < m - 1} = Set.Ioo 0 (m - 1) := by
      ext d
      change (d ∈ PF S ∧ d ≠ frob S) ∧ d < m - 1 ↔ 0 < d ∧ d < m - 1
      rw [hF]
      constructor
      · intro hd
        exact ⟨((hgap d).1 hd.1.1.1).1, hd.2⟩
      · rintro ⟨hdpos, hdlt⟩
        refine ⟨⟨⟨(hgap d).2 ⟨hdpos, by omega⟩, ?_⟩, ne_of_lt hdlt⟩, hdlt⟩
        intro s hs hsz
        have hms := hmin hs (Nat.pos_of_ne_zero hsz)
        exact hmem_of_ge (by omega)
    refine ⟨m - 1, (hgap _).2 ⟨by omega, by omega⟩, ?_, ?_⟩
    · simp [delSet, hF]
    · have hcoe : ((Finset.Ioo 0 (m - 1) : Finset ℕ) : Set ℕ) = Set.Ioo 0 (m - 1) := by
        ext d
        simp only [Finset.mem_coe, Finset.mem_Ioo, Set.mem_Ioo]
      rw [hcount, ← hcoe, Set.ncard_coe_finset, Nat.card_Ioo]
      omega
  · refine ⟨1, h1, fun h => hp h.1, ?_⟩
    have hnone : {d | d ∈ delSet S ∧ d < 1} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro d hd
      have hdlt : d < 1 := hd.2
      have hd0 : d = 0 := by omega
      exact hd.1.1.1 (hd0.symm ▸ hS.1.1)
    rw [hnone]
    simp

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨one_missing, ?_⟩
  intro hsurj
  let T : Set ℕ := ({2, 3} : Set ℕ)ᶜ
  have hTF : frob T = 3 := by
    change sSup (({2, 3} : Set ℕ)ᶜ)ᶜ = 3
    rw [compl_compl]
    have hgreat : IsGreatest ({2, 3} : Set ℕ) 3 := by
      refine ⟨by simp, ?_⟩
      intro k hk
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
      rcases hk with rfl | rfl <;> omega
    exact hgreat.isLUB.csSup_eq ⟨_, hgreat.1⟩
  have hTs : IsSymNumSet T := by
    refine ⟨⟨by simp [T], ?_⟩, ?_, ?_⟩
    · change (({2, 3} : Set ℕ)ᶜ)ᶜ.Finite
      simpa only [compl_compl] using (Set.finite_singleton (3 : ℕ)).insert 2
    · intro h
      have htwo : 2 ∈ T := h.symm ▸ Set.mem_univ 2
      simp [T] at htwo
    · intro a ha
      rw [hTF] at ha ⊢
      interval_cases a <;> decide
  obtain ⟨S, hS, hphi⟩ := hsurj T hTs
  exact one_missing S hS.1 hS.2.1 (hphi.symm ▸ (by decide : 1 ∈ T))
