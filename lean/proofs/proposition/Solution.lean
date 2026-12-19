import Mathlib
import Target

open Polynomial Finset UniqueFactorizationMonoid
noncomputable instance de16ClassicalDec : ∀ (p : Prop), Decidable p := Classical.propDecidable

-- ============ Polynomial side ============

noncomputable def de16chi (f : (ZMod 2)[X]) : ℤ :=
  if f.natDegree = 0 then 1 else if f.coeff (f.natDegree - 1) + f.coeff 1 = 0 then 1 else -1

def de16Good (f : (ZMod 2)[X]) : Prop := f.Monic ∧ f.coeff 0 = 1

noncomputable def de16polys (d : ℕ) : Finset ((ZMod 2)[X]) :=
  ((Finset.univ : Finset (Fin d → ZMod 2)).image
    (fun c => X ^ d + ∑ i : Fin d, C (c i) * X ^ (i : ℕ))).filter (fun f => f.coeff 0 = 1)

noncomputable def de16A (d : ℕ) : ℤ := ∑ f ∈ de16polys d, de16chi f

noncomputable def de16Irr (m : ℕ) : Finset ((ZMod 2)[X]) :=
  ((Finset.univ : Finset ((i : Fin (m + 1)) × (Fin (i : ℕ) → ZMod 2))).image
    (fun c => X ^ (c.1 : ℕ) + ∑ i : Fin (c.1 : ℕ), C (c.2 i) * X ^ (i : ℕ))).filter
    (fun f => Irreducible f ∧ f ≠ X ∧ f.coeff 0 = 1)

noncomputable def de16GP (P : (ZMod 2)[X]) : PowerSeries ℤ :=
  PowerSeries.mk (fun k => if P.natDegree ∣ k then de16chi P ^ (k / P.natDegree) else 0)

noncomputable def de16QP (P : (ZMod 2)[X]) : PowerSeries ℤ :=
  1 - PowerSeries.C (de16chi P) * PowerSeries.X ^ P.natDegree

theorem de16_zmod2 (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

theorem de16_sum_degree_lt (d : ℕ) (c : Fin d → ZMod 2) :
    (∑ i : Fin d, C (c i) * X ^ (i : ℕ) : (ZMod 2)[X]).degree < d := by
  apply lt_of_le_of_lt (degree_sum_le _ _)
  rw [Finset.sup_lt_iff (by simp)]
  intro i _
  apply lt_of_le_of_lt (degree_mul_le _ _)
  calc (C (c i)).degree + (X ^ (i : ℕ)).degree ≤ 0 + ((i : ℕ) : WithBot ℕ) := by
        gcongr
        · exact degree_C_le
        · exact degree_X_pow_le _
    _ < d := by rw [zero_add]; exact_mod_cast i.2

theorem de16_poly_coeff (d : ℕ) (c : Fin d → ZMod 2) :
    (X ^ d + ∑ i : Fin d, C (c i) * X ^ (i : ℕ) : (ZMod 2)[X]).Monic ∧
    (X ^ d + ∑ i : Fin d, C (c i) * X ^ (i : ℕ) : (ZMod 2)[X]).natDegree = d ∧
    ∀ i : Fin d, (X ^ d + ∑ i : Fin d, C (c i) * X ^ (i : ℕ) : (ZMod 2)[X]).coeff i = c i := by
  have hlt : (∑ i : Fin d, C (c i) * X ^ (i : ℕ) : (ZMod 2)[X]).degree < (X ^ d : (ZMod 2)[X]).degree := by
    rw [degree_X_pow]; exact de16_sum_degree_lt d c
  have hdeg : (X ^ d + ∑ i : Fin d, C (c i) * X ^ (i : ℕ) : (ZMod 2)[X]).natDegree = d := by
    rw [natDegree_add_eq_left_of_degree_lt hlt, natDegree_X_pow]
  have hmon : (X ^ d + ∑ i : Fin d, C (c i) * X ^ (i : ℕ) : (ZMod 2)[X]).Monic :=
    (monic_X_pow d).add_of_left hlt
  refine ⟨hmon, hdeg, fun i => ?_⟩
  rw [coeff_add, coeff_X_pow, ite_eq_right (by have := i.2; omega), zero_add, finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · rw [coeff_C_mul, coeff_X_pow, ite_eq_left rfl, mul_one]
  · intro j _ hj
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right (fun h => hj (Fin.ext h.symm)), mul_zero]
  · simp

theorem de16_mem_polys (d : ℕ) (f : (ZMod 2)[X]) :
    f ∈ de16polys d ↔ f.Monic ∧ f.natDegree = d ∧ f.coeff 0 = 1 := by
  unfold de16polys
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨c, _, rfl⟩, hc⟩
    obtain ⟨h1, h2, _⟩ := de16_poly_coeff d c
    exact ⟨h1, h2, hc⟩
  · rintro ⟨hm, hd, hc⟩
    refine ⟨⟨fun i => f.coeff i, Finset.mem_univ _, ?_⟩, hc⟩
    obtain ⟨h1, h2, h3⟩ := de16_poly_coeff d (fun i => f.coeff i)
    symm
    ext n
    by_cases hn : n < d
    · exact (h3 ⟨n, hn⟩).symm
    · by_cases hn' : n = d
      · subst hn'
        have e1 : f.coeff n = 1 := by rw [← hd]; exact hm.coeff_natDegree
        have e2 : (X ^ n + ∑ i : Fin n, C (f.coeff i) * X ^ (i : ℕ) : (ZMod 2)[X]).coeff n = 1 := by
          have := h1.coeff_natDegree; rwa [h2] at this
        rw [e1, e2]
      · have hdn : d < n := by omega
        rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by rw [h2]; omega)]

theorem de16_good_mul {f g : (ZMod 2)[X]} (hf : de16Good f) (hg : de16Good g) :
    de16Good (f * g) := by
  refine ⟨hf.1.mul hg.1, ?_⟩
  rw [mul_coeff_zero, hf.2, hg.2, mul_one]

theorem de16_good_one : de16Good (1 : (ZMod 2)[X]) := ⟨monic_one, by simp⟩

theorem de16_good_pow {P : (ZMod 2)[X]} (hP : de16Good P) (e : ℕ) : de16Good (P ^ e) := by
  induction e with
  | zero => simpa using de16_good_one
  | succ e ih => rw [pow_succ]; exact de16_good_mul ih hP

theorem de16_chi_mul {f g : (ZMod 2)[X]} (hf : de16Good f) (hg : de16Good g) :
    de16chi (f * g) = de16chi f * de16chi g := by
  have hf0 : f ≠ 0 := hf.1.ne_zero
  have hg0 : g ≠ 0 := hg.1.ne_zero
  by_cases hfd : f.natDegree = 0
  · have : f = 1 := eq_one_of_monic_natDegree_zero hf.1 hfd
    subst this; simp [de16chi]
  by_cases hgd : g.natDegree = 0
  · have : g = 1 := eq_one_of_monic_natDegree_zero hg.1 hgd
    subst this; simp [de16chi]
  have hd : 1 ≤ f.natDegree := Nat.one_le_iff_ne_zero.mpr hfd
  have he : 1 ≤ g.natDegree := Nat.one_le_iff_ne_zero.mpr hgd
  have hdeg : (f * g).natDegree = f.natDegree + g.natDegree := natDegree_mul hf0 hg0
  have hfl : f.coeff f.natDegree = 1 := hf.1.coeff_natDegree
  have hgl : g.coeff g.natDegree = 1 := hg.1.coeff_natDegree
  have htop : (f * g).coeff (f.natDegree + g.natDegree - 1) =
      f.coeff (f.natDegree - 1) + g.coeff (g.natDegree - 1) := by
    rw [coeff_mul]
    have hsub : ({(f.natDegree - 1, g.natDegree), (f.natDegree, g.natDegree - 1)} : Finset (ℕ × ℕ)) ⊆
        HasAntidiagonal.antidiagonal (f.natDegree + g.natDegree - 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [HasAntidiagonal.mem_antidiagonal]
      rcases hx with rfl | rfl <;> simp only <;> omega
    rw [← Finset.sum_sdiff hsub]
    have hz : ∑ x ∈ HasAntidiagonal.antidiagonal (f.natDegree + g.natDegree - 1) \
        {(f.natDegree - 1, g.natDegree), (f.natDegree, g.natDegree - 1)}, f.coeff x.1 * g.coeff x.2 = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      simp only [Finset.mem_sdiff, HasAntidiagonal.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton] at hx
      obtain ⟨hx, hne⟩ := hx
      push Not at hne
      by_cases h1 : f.natDegree < x.1
      · rw [coeff_eq_zero_of_natDegree_lt h1, zero_mul]
      · by_cases h2 : g.natDegree < x.2
        · rw [coeff_eq_zero_of_natDegree_lt h2, mul_zero]
        · exfalso
          rcases (show x.1 = f.natDegree - 1 ∨ x.1 = f.natDegree by omega) with e1 | e1
          · exact hne.1 (Prod.ext e1 (by omega))
          · exact hne.2 (Prod.ext e1 (by omega))
    rw [hz, zero_add, Finset.sum_pair (by simp only [ne_eq, Prod.mk.injEq]; omega)]
    simp only
    rw [hgl, hfl, mul_one, one_mul, add_comm]
  have hone : (f * g).coeff 1 = f.coeff 1 + g.coeff 1 := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [hf.2, hg.2, mul_one, one_mul, add_comm]
  unfold de16chi
  rw [hdeg, ite_eq_right (by omega), ite_eq_right hfd, ite_eq_right hgd, htop, hone]
  have key : f.coeff (f.natDegree - 1) + g.coeff (g.natDegree - 1) + (f.coeff 1 + g.coeff 1) =
      (f.coeff (f.natDegree - 1) + f.coeff 1) + (g.coeff (g.natDegree - 1) + g.coeff 1) := by ring
  rw [key]
  set a := f.coeff (f.natDegree - 1) + f.coeff 1
  set b := g.coeff (g.natDegree - 1) + g.coeff 1
  rcases de16_zmod2 a with ha | ha <;> rcases de16_zmod2 b with hb | hb <;>
    rw [ha, hb] <;> simp [CharTwo.add_self_eq_zero] 

theorem de16_chi_pow {P : (ZMod 2)[X]} (hP : de16Good P) (e : ℕ) :
    de16chi (P ^ e) = de16chi P ^ e := by
  induction e with
  | zero => simp [de16chi]
  | succ e ih =>
    rw [pow_succ, de16_chi_mul (de16_good_pow hP e) hP, ih, pow_succ]

theorem de16_coeff0_ne_X : ¬ ((X : (ZMod 2)[X]).coeff 0 = 1) := by simp

theorem de16_mem_Irr (m : ℕ) (P : (ZMod 2)[X]) :
    P ∈ de16Irr m ↔ Irreducible P ∧ P.Monic ∧ P ≠ X ∧ P.coeff 0 = 1 ∧ P.natDegree ≤ m := by
  unfold de16Irr
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨c, _, rfl⟩, hirr, hX, hc⟩
    obtain ⟨h1, h2, _⟩ := de16_poly_coeff (c.1 : ℕ) c.2
    exact ⟨hirr, h1, hX, hc, by rw [h2]; have := c.1.2; omega⟩
  · rintro ⟨hirr, hm, hX, hc, hdm⟩
    refine ⟨⟨⟨⟨P.natDegree, by omega⟩, fun i => P.coeff i⟩, Finset.mem_univ _, ?_⟩, hirr, hX, hc⟩
    obtain ⟨h1, h2, h3⟩ := de16_poly_coeff P.natDegree (fun i => P.coeff i)
    symm
    ext n
    by_cases hn : n < P.natDegree
    · exact (h3 ⟨n, hn⟩).symm
    · by_cases hn' : n = P.natDegree
      · subst hn'
        have e2 := h1.coeff_natDegree
        rw [h2] at e2
        rw [hm.coeff_natDegree, e2]
      · have : P.natDegree < n := by omega
        rw [coeff_eq_zero_of_natDegree_lt this, coeff_eq_zero_of_natDegree_lt (by rw [h2]; omega)]

theorem de16_factor_good {P : (ZMod 2)[X]} (_hP : Irreducible P) (hm : P.Monic) (hc : P.coeff 0 = 1) :
    de16Good P := ⟨hm, hc⟩

theorem de16_X_not_dvd {f : (ZMod 2)[X]} (hf : f.coeff 0 = 1) : ¬ (X : (ZMod 2)[X]) ∣ f := by
  intro h
  have := Polynomial.X_dvd_iff.mp h
  rw [this] at hf
  simp at hf

theorem de16_norm_factor_mem {m : ℕ} {f P : (ZMod 2)[X]} (hf : de16Good f) (hd : f.natDegree ≤ m)
    (hP : P ∈ normalizedFactors f) : P ∈ de16Irr m := by
  have hf0 : f ≠ 0 := hf.1.ne_zero
  rw [Polynomial.mem_normalizedFactors_iff hf0] at hP
  obtain ⟨hirr, hmon, hdvd⟩ := hP
  rw [de16_mem_Irr]
  have hPX : P ≠ X := by
    intro h; subst h; exact de16_X_not_dvd hf.2 hdvd
  have hc : P.coeff 0 = 1 := by
    have h0 : P.coeff 0 ≠ 0 := by
      intro h
      have hX : (X : (ZMod 2)[X]) ∣ P := Polynomial.X_dvd_iff.mpr h
      obtain ⟨c, hc⟩ := hX
      rcases hirr.isUnit_or_isUnit hc with h | h
      · exact not_isUnit_X h
      · apply hPX
        rw [hc]
        obtain ⟨r, hr, hru⟩ := Polynomial.isUnit_iff.mp h
        rcases de16_zmod2 r with h' | h'
        · exact absurd h' hr.ne_zero
        · rw [← hru, h', map_one, mul_one]
    rcases de16_zmod2 (P.coeff 0) with h | h
    · exact absurd h h0
    · exact h
  have hdeg : P.natDegree ≤ f.natDegree := natDegree_le_of_dvd hdvd hf0
  exact ⟨hirr, hmon, hPX, hc, by omega⟩

theorem de16_prod_nf {f : (ZMod 2)[X]} (hf : f.Monic) :
    (normalizedFactors f).prod = f := by
  have := Polynomial.leadingCoeff_mul_prod_normalizedFactors (R := ZMod 2) f
  rwa [hf.leadingCoeff, map_one, one_mul] at this

noncomputable def de16expo (f P : (ZMod 2)[X]) : ℕ := (normalizedFactors f).count P

theorem de16_prod_good_aux {m : ℕ} (e : (ZMod 2)[X] → ℕ) :
    ∀ s : Finset ((ZMod 2)[X]), s ⊆ de16Irr m → de16Good (∏ P ∈ s, P ^ e P) := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simpa using de16_good_one
  | insert Q s hQs ih =>
    intro hs
    rw [Finset.prod_insert hQs]
    apply de16_good_mul
    · have := (de16_mem_Irr m Q).mp (hs (Finset.mem_insert_self _ _))
      exact de16_good_pow ⟨this.2.1, this.2.2.2.1⟩ _
    · exact ih (fun T hT => hs (Finset.mem_insert_of_mem hT))

theorem de16_chi_prod_aux {m : ℕ} (e : (ZMod 2)[X] → ℕ) :
    ∀ s : Finset ((ZMod 2)[X]), s ⊆ de16Irr m →
      de16chi (∏ P ∈ s, P ^ e P) = ∏ P ∈ s, de16chi P ^ e P := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp [de16chi]
  | insert Q s hQs ih =>
    intro hs
    have hs' : s ⊆ de16Irr m := fun T hT => hs (Finset.mem_insert_of_mem hT)
    rw [Finset.prod_insert hQs, Finset.prod_insert hQs]
    have hQ := (de16_mem_Irr m Q).mp (hs (Finset.mem_insert_self _ _))
    rw [de16_chi_mul (de16_good_pow ⟨hQ.2.1, hQ.2.2.2.1⟩ _) (de16_prod_good_aux e s hs'),
      de16_chi_pow ⟨hQ.2.1, hQ.2.2.2.1⟩, ih hs']

theorem de16_nf_prod_aux {m : ℕ} (e : (ZMod 2)[X] → ℕ) :
    ∀ s : Finset ((ZMod 2)[X]), s ⊆ de16Irr m →
      normalizedFactors (∏ P ∈ s, P ^ e P) = ∑ P ∈ s, Multiset.replicate (e P) P := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | insert Q s hQs ih =>
    intro hs
    have hs' : s ⊆ de16Irr m := fun T hT => hs (Finset.mem_insert_of_mem hT)
    have hQ := (de16_mem_Irr m Q).mp (hs (Finset.mem_insert_self _ _))
    rw [Finset.prod_insert hQs, Finset.sum_insert hQs,
      normalizedFactors_mul (pow_ne_zero _ hQ.1.ne_zero) (de16_prod_good_aux e s hs').1.ne_zero,
      ih hs', Irreducible.normalizedFactors_pow hQ.1, hQ.2.1.normalize_eq_self]

theorem de16_factor_prod_expo {m : ℕ} {f : (ZMod 2)[X]} (hf : de16Good f) (hd : f.natDegree ≤ m) :
    ∏ P ∈ de16Irr m, P ^ de16expo f P = f := by
  have hsub : (normalizedFactors f).toFinset ⊆ de16Irr m := by
    intro P hP
    exact de16_norm_factor_mem hf hd (Multiset.mem_toFinset.mp hP)
  have h1 := Finset.prod_multiset_count_of_subset (normalizedFactors f) (de16Irr m) hsub
  unfold de16expo
  rw [← h1, de16_prod_nf hf.1]

theorem de16_factor_deg_expo {m : ℕ} {f : (ZMod 2)[X]} (hf : de16Good f) (hd : f.natDegree ≤ m) :
    ∑ P ∈ de16Irr m, de16expo f P * P.natDegree = f.natDegree := by
  conv_rhs => rw [← de16_factor_prod_expo hf hd]
  rw [natDegree_prod _ _ (fun P hP => pow_ne_zero _ ((de16_mem_Irr m P).mp hP).1.ne_zero)]
  apply Finset.sum_congr rfl
  intro P hP
  rw [natDegree_pow]

theorem de16_factor_chi_expo {m : ℕ} {f : (ZMod 2)[X]} (hf : de16Good f) (hd : f.natDegree ≤ m) :
    ∏ P ∈ de16Irr m, de16chi P ^ de16expo f P = de16chi f := by
  rw [← de16_chi_prod_aux _ _ (Finset.Subset.refl _), de16_factor_prod_expo hf hd]

theorem de16_expo_unique {m : ℕ} (e : (ZMod 2)[X] → ℕ) :
    ∀ P ∈ de16Irr m, de16expo (∏ Q ∈ de16Irr m, Q ^ e Q) P = e P := by
  intro P hP
  unfold de16expo
  rw [de16_nf_prod_aux e _ (Finset.Subset.refl _), Multiset.count_sum']
  rw [Finset.sum_eq_single P]
  · simp
  · intro Q hQ hQP
    rw [Multiset.count_replicate, ite_eq_right hQP]
  · intro h; exact absurd hP h

-- exponent vectors
abbrev de16Vec (m : ℕ) := {P // P ∈ de16Irr m} → ℕ

noncomputable def de16vecs (m d : ℕ) : Finset (de16Vec m) :=
  Fintype.piFinset (fun _ => Finset.range (d + 1)) |>.filter
    (fun e => ∑ P : {P // P ∈ de16Irr m}, e P * (P : (ZMod 2)[X]).natDegree = d)

noncomputable def de16polyOf (m : ℕ) (e : de16Vec m) : (ZMod 2)[X] :=
  ∏ P : {P // P ∈ de16Irr m}, (P : (ZMod 2)[X]) ^ e P

theorem de16_prod_subtype (m : ℕ) (g : (ZMod 2)[X] → (ZMod 2)[X]) :
    ∏ P : {P // P ∈ de16Irr m}, g P = ∏ P ∈ de16Irr m, g P :=
  Finset.prod_coe_sort _ _

theorem de16_sum_subtype (m : ℕ) (g : (ZMod 2)[X] → ℕ) :
    ∑ P : {P // P ∈ de16Irr m}, g P = ∑ P ∈ de16Irr m, g P :=
  Finset.sum_coe_sort _ _

theorem de16_deg_pos {m : ℕ} {P : (ZMod 2)[X]} (hP : P ∈ de16Irr m) : 1 ≤ P.natDegree :=
  ((de16_mem_Irr m P).mp hP).1.natDegree_pos

theorem de16_mem_vecs (m d : ℕ) (e : de16Vec m) :
    e ∈ de16vecs m d ↔ ∑ P : {P // P ∈ de16Irr m}, e P * (P : (ZMod 2)[X]).natDegree = d := by
  unfold de16vecs
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun P => ?_, h⟩
    rw [Finset.mem_range]
    have hle : e P * (P : (ZMod 2)[X]).natDegree ≤ d := by
      rw [← h]; exact Finset.single_le_sum (f := fun P : {P // P ∈ de16Irr m} => e P * (P : (ZMod 2)[X]).natDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ P)
    have := de16_deg_pos P.2
    nlinarith

noncomputable def de16vecOf (m : ℕ) (f : (ZMod 2)[X]) : de16Vec m := fun P => de16expo f P

theorem de16_polyOf_vecOf {m d : ℕ} {f : (ZMod 2)[X]} (hf : f ∈ de16polys d) (hdm : d ≤ m) :
    de16polyOf m (de16vecOf m f) = f := by
  rw [de16_mem_polys] at hf
  unfold de16polyOf de16vecOf
  rw [de16_prod_subtype m (fun P => P ^ de16expo f P)]
  exact de16_factor_prod_expo ⟨hf.1, hf.2.2⟩ (by omega)

theorem de16_vecOf_mem {m d : ℕ} {f : (ZMod 2)[X]} (hf : f ∈ de16polys d) (hdm : d ≤ m) :
    de16vecOf m f ∈ de16vecs m d := by
  rw [de16_mem_polys] at hf
  rw [de16_mem_vecs]
  unfold de16vecOf
  rw [de16_sum_subtype m (fun P => de16expo f P * P.natDegree)]
  rw [de16_factor_deg_expo ⟨hf.1, hf.2.2⟩ (by omega), hf.2.1]

theorem de16_polyOf_eq (m : ℕ) (e : de16Vec m) :
    de16polyOf m e = ∏ P ∈ (de16Irr m).attach, (P : (ZMod 2)[X]) ^ e P := rfl

theorem de16_prod_attach (m : ℕ) (e : de16Vec m) :
    ∏ P ∈ (de16Irr m).attach, (P : (ZMod 2)[X]) ^ e P =
    ∏ P ∈ de16Irr m, P ^ (if h : P ∈ de16Irr m then e ⟨P, h⟩ else 0) := by
  rw [← Finset.prod_attach (de16Irr m) (fun P => P ^ (if h : P ∈ de16Irr m then e ⟨P, h⟩ else 0))]
  apply Finset.prod_congr rfl
  intro P _
  simp [P.2]

noncomputable def de16ext (m : ℕ) (e : de16Vec m) : (ZMod 2)[X] → ℕ :=
  fun P => if h : P ∈ de16Irr m then e ⟨P, h⟩ else 0

theorem de16_polyOf_good (m : ℕ) (e : de16Vec m) : de16Good (de16polyOf m e) := by
  rw [de16_polyOf_eq, de16_prod_attach]
  exact de16_prod_good_aux _ _ (Finset.Subset.refl _)

theorem de16_polyOf_chi (m : ℕ) (e : de16Vec m) :
    de16chi (de16polyOf m e) = ∏ P : {P // P ∈ de16Irr m}, de16chi P ^ e P := by
  rw [de16_polyOf_eq, de16_prod_attach, de16_chi_prod_aux _ _ (Finset.Subset.refl _)]
  rw [← Finset.prod_attach (de16Irr m) (fun P => de16chi P ^ (if h : P ∈ de16Irr m then e ⟨P, h⟩ else 0))]
  apply Finset.prod_congr rfl
  intro P _
  simp [P.2]

theorem de16_polyOf_deg (m : ℕ) (e : de16Vec m) :
    (de16polyOf m e).natDegree = ∑ P : {P // P ∈ de16Irr m}, e P * (P : (ZMod 2)[X]).natDegree := by
  rw [de16_polyOf_eq, de16_prod_attach,
    natDegree_prod _ _ (fun P hP => pow_ne_zero _ ((de16_mem_Irr m P).mp hP).1.ne_zero)]
  rw [← Finset.sum_attach (de16Irr m) (fun P => ((P ^ (if h : P ∈ de16Irr m then e ⟨P, h⟩ else 0)).natDegree))]
  apply Finset.sum_congr rfl
  intro P _
  rw [natDegree_pow]
  simp [P.2]

theorem de16_vecOf_polyOf (m : ℕ) (e : de16Vec m) : de16vecOf m (de16polyOf m e) = e := by
  funext P
  unfold de16vecOf
  rw [de16_polyOf_eq, de16_prod_attach]
  have := de16_expo_unique (m := m) (de16ext m e) P P.2
  unfold de16ext at this
  simpa [P.2] using this

theorem de16_sum_polys_eq_vecs {m d : ℕ} (hdm : d ≤ m) :
    de16A d = ∑ e ∈ de16vecs m d, ∏ P : {P // P ∈ de16Irr m}, de16chi P ^ e P := by
  unfold de16A
  symm
  apply Finset.sum_nbij (fun e => de16polyOf m e)
  · intro e he
    rw [de16_mem_vecs] at he
    rw [de16_mem_polys]
    have hg := de16_polyOf_good m e
    exact ⟨hg.1, by rw [de16_polyOf_deg, he], hg.2⟩
  · intro e1 _ e2 _ h
    have := congrArg (de16vecOf m) h
    rwa [de16_vecOf_polyOf, de16_vecOf_polyOf] at this
  · intro f hf
    refine ⟨de16vecOf m f, ?_, ?_⟩
    · exact de16_vecOf_mem (Finset.mem_coe.mp hf) hdm
    · exact de16_polyOf_vecOf (Finset.mem_coe.mp hf) hdm
  · intro e _
    exact (de16_polyOf_chi m e).symm

-- power series
theorem de16_coeff_GP (P : (ZMod 2)[X]) (k : ℕ) :
    PowerSeries.coeff k (de16GP P) = if P.natDegree ∣ k then de16chi P ^ (k / P.natDegree) else 0 :=
  PowerSeries.coeff_mk _ _

theorem de16_QP_GP {m : ℕ} {P : (ZMod 2)[X]} (hP : P ∈ de16Irr m) :
    de16QP P * de16GP P = 1 := by
  have hdeg := de16_deg_pos hP
  ext k
  unfold de16QP
  rw [sub_mul, one_mul, map_sub]
  -- coeff of C c * X^d * G
  have hc : ∀ n, PowerSeries.coeff n (PowerSeries.C (de16chi P) * PowerSeries.X ^ P.natDegree * de16GP P) =
      if P.natDegree ≤ n then de16chi P * PowerSeries.coeff (n - P.natDegree) (de16GP P) else 0 := by
    intro n
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    split_ifs <;> ring
  rw [hc]
  rw [de16_coeff_GP, PowerSeries.coeff_one]
  by_cases hk : k = 0
  · subst hk
    simp [Nat.not_le.mpr hdeg]
  · rw [ite_eq_right hk]
    by_cases hle : P.natDegree ≤ k
    · rw [ite_eq_left hle, de16_coeff_GP]
      by_cases hdvd : P.natDegree ∣ k
      · have hdvd' : P.natDegree ∣ (k - P.natDegree) := Nat.dvd_sub hdvd (dvd_refl _)
        simp only [hdvd, hdvd', ite_true]
        obtain ⟨t, ht⟩ := hdvd
        have ht1 : 1 ≤ t := by
          rcases t with _ | t
          · simp at ht; omega
          · omega
        have hq : k / P.natDegree = t := by rw [ht, Nat.mul_div_cancel_left _ (by omega)]
        have hq' : (k - P.natDegree) / P.natDegree = t - 1 := by
          rw [ht, show P.natDegree * t - P.natDegree = P.natDegree * (t - 1) by rw [Nat.mul_sub, mul_one]]
          rw [Nat.mul_div_cancel_left _ (by omega)]
        rw [hq, hq', ← pow_succ', Nat.sub_add_cancel ht1, sub_self]
      · have hdvd' : ¬ P.natDegree ∣ (k - P.natDegree) := by
          intro h
          apply hdvd
          have := Nat.dvd_add h (dvd_refl P.natDegree)
          rwa [Nat.sub_add_cancel hle] at this
        simp [hdvd, hdvd']
    · rw [ite_eq_right hle]
      have hdvd : ¬ P.natDegree ∣ k := by
        intro h
        have := Nat.le_of_dvd (by omega) h
        linarith
      simp [hdvd]

theorem de16_Q_prod_G (m : ℕ) :
    (∏ P ∈ de16Irr m, de16QP P) * (∏ P ∈ de16Irr m, de16GP P) = 1 := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro P hP
  exact de16_QP_GP hP

theorem de16_coeff_prodG (m d : ℕ) :
    PowerSeries.coeff d (∏ P ∈ de16Irr m, de16GP P) =
      ∑ l ∈ Finset.finsuppAntidiag (de16Irr m) d, ∏ P ∈ de16Irr m, PowerSeries.coeff (l P) (de16GP P) :=
  PowerSeries.coeff_prod _ _ _

theorem de16_finsupp_support {m d : ℕ} {l : (ZMod 2)[X] →₀ ℕ}
    (hl : l ∈ Finset.finsuppAntidiag (de16Irr m) d) : ∀ P, l P ≠ 0 → P ∈ de16Irr m := by
  intro P hP
  have := (Finset.mem_finsuppAntidiag.mp hl).2
  exact this (Finsupp.mem_support_iff.mpr hP)

noncomputable def de16lv (m : ℕ) (l : (ZMod 2)[X] →₀ ℕ) : de16Vec m := fun P => l P / (P : (ZMod 2)[X]).natDegree

noncomputable def de16vl (m : ℕ) (e : de16Vec m) : (ZMod 2)[X] →₀ ℕ :=
  ∑ P : {P // P ∈ de16Irr m}, Finsupp.single (P : (ZMod 2)[X]) (e P * (P : (ZMod 2)[X]).natDegree)

theorem de16_vl_apply (m : ℕ) (e : de16Vec m) (Q : (ZMod 2)[X]) :
    de16vl m e Q = if h : Q ∈ de16Irr m then e ⟨Q, h⟩ * Q.natDegree else 0 := by
  unfold de16vl
  rw [Finsupp.finsetSum_apply]
  by_cases h : Q ∈ de16Irr m
  · rw [dite_eq_left h, Finset.sum_eq_single ⟨Q, h⟩]
    · simp
    · intro P _ hP
      rw [Finsupp.single_apply, ite_eq_right]
      intro hPQ
      exact hP (Subtype.ext hPQ)
    · simp
  · rw [dite_eq_right h]
    apply Finset.sum_eq_zero
    intro P _
    rw [Finsupp.single_apply, ite_eq_right]
    intro hPQ
    exact h (hPQ ▸ P.2)

theorem de16_prod_coeff_GP (m : ℕ) (l : (ZMod 2)[X] →₀ ℕ) :
    ∏ P ∈ de16Irr m, PowerSeries.coeff (l P) (de16GP P) =
      if (∀ P ∈ de16Irr m, P.natDegree ∣ l P) then ∏ P : {P // P ∈ de16Irr m}, de16chi P ^ de16lv m l P
      else 0 := by
  by_cases h : ∀ P ∈ de16Irr m, P.natDegree ∣ l P
  · rw [ite_eq_left h]
    rw [← Finset.prod_attach (de16Irr m) (fun P => PowerSeries.coeff (l P) (de16GP P))]
    apply Finset.prod_congr rfl
    intro P _
    rw [de16_coeff_GP, ite_eq_left (h P P.2)]
    rfl
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨P, hP, hnd⟩ := h
    apply Finset.prod_eq_zero hP
    rw [de16_coeff_GP, ite_eq_right hnd]

theorem de16_coeff_prodG_vecs (m d : ℕ) :
    PowerSeries.coeff d (∏ P ∈ de16Irr m, de16GP P) =
      ∑ e ∈ de16vecs m d, ∏ P : {P // P ∈ de16Irr m}, de16chi P ^ e P := by
  rw [de16_coeff_prodG]
  simp_rw [de16_prod_coeff_GP]
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_nbij (fun e => de16vl m e)
  · intro e he
    rw [de16_mem_vecs] at he
    rw [Finset.mem_filter, Finset.mem_finsuppAntidiag]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [← he]
      symm
      apply Finset.sum_of_injOn (fun P : {P // P ∈ de16Irr m} => (P : (ZMod 2)[X]))
      · intro P _ Q _ h; exact Subtype.ext h
      · intro P _; exact Finset.mem_coe.mpr P.2
      · intro Q hQ hQn
        exfalso
        apply hQn
        simp only [Set.mem_image, Finset.mem_coe, Finset.mem_univ, true_and]
        exact ⟨⟨Q, hQ⟩, rfl⟩
      · intro P _
        rw [de16_vl_apply, dite_eq_left P.2]
    · intro P hP
      rw [Finsupp.mem_support_iff] at hP
      rw [de16_vl_apply] at hP
      by_contra h
      rw [dite_eq_right h] at hP
      exact hP rfl
    · intro P hP
      rw [de16_vl_apply, dite_eq_left hP]
      exact Dvd.intro_left _ rfl
  · intro e1 _ e2 _ h
    funext P
    have hP := congrArg (fun l => l (P : (ZMod 2)[X])) h
    simp only [de16_vl_apply, P.2, dite_true] at hP
    exact Nat.eq_of_mul_eq_mul_right (by have := de16_deg_pos P.2; omega) hP
  · intro l hl
    rw [Finset.mem_coe, Finset.mem_filter] at hl
    refine ⟨de16lv m l, ?_, ?_⟩
    · rw [Finset.mem_coe, de16_mem_vecs]
      have hsum := (Finset.mem_finsuppAntidiag.mp hl.1).1
      rw [← hsum]
      have e1 : ∑ P : {P // P ∈ de16Irr m}, de16lv m l P * (P : (ZMod 2)[X]).natDegree
          = ∑ P ∈ de16Irr m, l P / P.natDegree * P.natDegree :=
            Finset.sum_attach (de16Irr m) (fun P => l P / P.natDegree * P.natDegree)
      have e2 : ∑ P ∈ de16Irr m, l P / P.natDegree * P.natDegree = ∑ P ∈ de16Irr m, l P :=
            Finset.sum_congr rfl (fun P hP => Nat.div_mul_cancel (hl.2 P hP))
      have e3 : ∑ P ∈ de16Irr m, l P = l.sum (fun _ x => x) :=
            (Finset.sum_subset ((Finset.mem_finsuppAntidiag.mp hl.1).2) (fun P _ hP => by simpa using hP)).symm
      rw [e1, e2, e3]
    · ext Q
      rw [de16_vl_apply]
      by_cases hQ : Q ∈ de16Irr m
      · rw [dite_eq_left hQ]
        unfold de16lv
        exact Nat.div_mul_cancel (hl.2 Q hQ)
      · rw [dite_eq_right hQ]
        symm
        by_contra h
        exact hQ ((Finset.mem_finsuppAntidiag.mp hl.1).2 (Finsupp.mem_support_iff.mpr h))
  · intro e _
    apply Finset.prod_congr rfl
    intro P _
    congr 1
    show e P = de16vl m e P / (P : (ZMod 2)[X]).natDegree
    rw [de16_vl_apply, dite_eq_left P.2]
    exact (Nat.mul_div_cancel _ (by have := de16_deg_pos P.2; omega)).symm

theorem de16_A_eq_coeff (m d : ℕ) (hdm : d ≤ m) :
    de16A d = PowerSeries.coeff d (∏ P ∈ de16Irr m, de16GP P) := by
  rw [de16_sum_polys_eq_vecs hdm, de16_coeff_prodG_vecs]

theorem de16_polys_zero : de16polys 0 = {1} := by
  ext f
  rw [de16_mem_polys, Finset.mem_singleton]
  constructor
  · rintro ⟨hm, hd, _⟩
    exact eq_one_of_monic_natDegree_zero hm hd
  · rintro rfl
    exact ⟨monic_one, natDegree_one, by simp⟩

theorem de16_A_zero : de16A 0 = 1 := by
  unfold de16A
  rw [de16_polys_zero, Finset.sum_singleton]
  simp [de16chi]

theorem de16_polys_one : de16polys 1 = {X + 1} := by
  ext f
  rw [de16_mem_polys, Finset.mem_singleton]
  constructor
  · rintro ⟨hm, hd, hc⟩
    ext n
    match n with
    | 0 => simp [hc]
    | 1 =>
      have := hm.coeff_natDegree
      rw [hd] at this
      rw [this, coeff_add, coeff_X_one, coeff_one]; simp
    | (k + 2) =>
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      symm
      apply coeff_eq_zero_of_natDegree_lt
      have : (X + 1 : (ZMod 2)[X]).natDegree ≤ 1 := le_trans (natDegree_add_le _ _) (by simp [natDegree_X])
      linarith
  · rintro rfl
    exact ⟨monic_X_add_C 1, natDegree_X_add_C 1, by simp⟩

theorem de16_A_one : de16A 1 = 1 := by
  unfold de16A
  rw [de16_polys_one, Finset.sum_singleton]
  unfold de16chi
  rw [show (X + 1 : (ZMod 2)[X]).natDegree = 1 from natDegree_X_add_C 1]
  simp [coeff_add, coeff_one]
  decide

theorem de16_deg_X2_add {q : (ZMod 2)[X]} (hq : q.degree < 2) :
    (X ^ 2 + q).natDegree = 2 ∧ (X ^ 2 + q).Monic := by
  have : q.degree < (X ^ 2 : (ZMod 2)[X]).degree := by rw [degree_X_pow]; exact_mod_cast hq
  exact ⟨by rw [natDegree_add_eq_left_of_degree_lt this, natDegree_X_pow], (monic_X_pow 2).add_of_left this⟩

theorem de16_coeff_X2_1 (n : ℕ) : (X ^ 2 + 1 : (ZMod 2)[X]).coeff n = if n = 2 then 1 else if n = 0 then 1 else 0 := by
  rw [coeff_add, coeff_X_pow, coeff_one]
  split_ifs <;> simp_all

theorem de16_coeff_X2_X_1 (n : ℕ) : (X ^ 2 + X + 1 : (ZMod 2)[X]).coeff n = if n = 2 then 1 else if n ≤ 1 then 1 else 0 := by
  rw [coeff_add, coeff_add, coeff_X_pow, coeff_X, coeff_one]
  split_ifs <;> simp_all; all_goals omega

theorem de16_polys_two : de16polys 2 = {X ^ 2 + 1, X ^ 2 + X + 1} := by
  ext f
  rw [de16_mem_polys, Finset.mem_insert, Finset.mem_singleton]
  have hdeg1 : (1 : (ZMod 2)[X]).degree < 2 := lt_of_le_of_lt degree_one_le (by norm_num)
  have hdegX : (X + 1 : (ZMod 2)[X]).degree < 2 := lt_of_le_of_lt (degree_add_le _ _) (by simp)
  constructor
  · rintro ⟨hm, hd, hc⟩
    have hcoeff : ∀ n, 3 ≤ n → f.coeff n = 0 := fun n hn => coeff_eq_zero_of_natDegree_lt (by omega)
    have h2 : f.coeff 2 = 1 := by have := hm.coeff_natDegree; rwa [hd] at this
    rcases de16_zmod2 (f.coeff 1) with h | h
    · left
      ext n
      rw [de16_coeff_X2_1]
      match n with
      | 0 => simp [hc]
      | 1 => simp [h]
      | 2 => simp [h2]
      | (k + 3) => rw [hcoeff _ (by omega)]; simp
    · right
      ext n
      rw [de16_coeff_X2_X_1]
      match n with
      | 0 => simp [hc]
      | 1 => simp [h]
      | 2 => simp [h2]
      | (k + 3) => rw [hcoeff _ (by omega)]; simp
  · rintro (rfl | rfl)
    · exact ⟨(de16_deg_X2_add hdeg1).2, (de16_deg_X2_add hdeg1).1, by simp⟩
    · have hq : (X ^ 2 + X + 1 : (ZMod 2)[X]) = X ^ 2 + (X + 1) := by ring
      rw [hq]
      exact ⟨(de16_deg_X2_add hdegX).2, (de16_deg_X2_add hdegX).1, by simp⟩

theorem de16_A_two : de16A 2 = 2 := by
  unfold de16A
  rw [de16_polys_two, Finset.sum_insert (by
    intro h
    rw [Finset.mem_singleton] at h
    have := congrArg (fun p : (ZMod 2)[X] => p.coeff 1) h
    simp at this), Finset.sum_singleton]
  have hdeg1 : (1 : (ZMod 2)[X]).degree < 2 := lt_of_le_of_lt degree_one_le (by norm_num)
  have hdegX : (X + 1 : (ZMod 2)[X]).degree < 2 := lt_of_le_of_lt (degree_add_le _ _) (by simp)
  have h1 := (de16_deg_X2_add hdeg1).1
  have h2 : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by
    have hq : (X ^ 2 + X + 1 : (ZMod 2)[X]) = X ^ 2 + (X + 1) := by ring
    rw [hq]; exact (de16_deg_X2_add hdegX).1
  unfold de16chi
  rw [h1, h2]
  have e1 : (X ^ 2 + 1 : (ZMod 2)[X]).coeff 1 = 0 := by rw [de16_coeff_X2_1]; simp
  have e2 : (X ^ 2 + X + 1 : (ZMod 2)[X]).coeff 1 = 1 := by rw [de16_coeff_X2_X_1]; simp
  rw [e1, e2]
  decide

theorem de16_A_ge_three (d : ℕ) (hd : 3 ≤ d) : de16A d = 0 := by
  unfold de16A
  have hmem : ∀ f ∈ de16polys d, f + X ∈ de16polys d := by
    intro f hf
    rw [de16_mem_polys] at hf ⊢
    obtain ⟨hm, hdeg, hc⟩ := hf
    have hX : (X : (ZMod 2)[X]).degree < f.degree := by
      rw [degree_X, degree_eq_natDegree hm.ne_zero, hdeg]
      exact_mod_cast (by omega : 1 < d)
    refine ⟨hm.add_of_left hX, ?_, ?_⟩
    · rw [natDegree_add_eq_left_of_degree_lt hX, hdeg]
    · rw [coeff_add, hc, coeff_X_zero, add_zero]
  have hinv : ∑ f ∈ de16polys d, de16chi (f + X) = ∑ f ∈ de16polys d, de16chi f := by
    apply Finset.sum_nbij (fun f => f + X)
    · intro f hf; exact Finset.mem_coe.mpr (hmem f (Finset.mem_coe.mp hf))
    · intro f _ g _ h
      have := congrArg (fun p : (ZMod 2)[X] => p + X) h
      simpa [add_assoc, CharTwo.add_self_eq_zero] using this
    · intro f hf
      refine ⟨f + X, Finset.mem_coe.mpr (hmem f (Finset.mem_coe.mp hf)), ?_⟩
      simp [add_assoc, CharTwo.add_self_eq_zero]
    · intro f _
      simp
  have hneg : ∀ f ∈ de16polys d, de16chi (f + X) = - de16chi f := by
    intro f hf
    rw [de16_mem_polys] at hf
    obtain ⟨hm, hdeg, hc⟩ := hf
    have hX : (X : (ZMod 2)[X]).degree < f.degree := by
      rw [degree_X, degree_eq_natDegree hm.ne_zero, hdeg]
      exact_mod_cast (by omega : 1 < d)
    have hd' : (f + X).natDegree = d := by rw [natDegree_add_eq_left_of_degree_lt hX, hdeg]
    unfold de16chi
    rw [hd', hdeg]
    simp only [show ¬ d = 0 by omega, ite_false]
    have c1 : (f + X).coeff (d - 1) = f.coeff (d - 1) := by
      rw [coeff_add, coeff_X, ite_eq_right (by omega), add_zero]
    have c2 : (f + X).coeff 1 = f.coeff 1 + 1 := by
      rw [coeff_add, coeff_X, ite_eq_left rfl]
    rw [c1, c2]
    have key : f.coeff (d - 1) + (f.coeff 1 + 1) = (f.coeff (d - 1) + f.coeff 1) + 1 := by ring
    rw [key]
    rcases de16_zmod2 (f.coeff (d - 1) + f.coeff 1) with h | h
    · rw [h]; norm_num
    · rw [h]; simp [CharTwo.add_self_eq_zero]
  have hs : ∑ f ∈ de16polys d, de16chi f = - ∑ f ∈ de16polys d, de16chi f := by
    calc ∑ f ∈ de16polys d, de16chi f = ∑ f ∈ de16polys d, de16chi (f + X) := hinv.symm
      _ = ∑ f ∈ de16polys d, -de16chi f := Finset.sum_congr rfl hneg
      _ = -∑ f ∈ de16polys d, de16chi f := Finset.sum_neg_distrib _
  linarith

def de16frob (m : ℕ) : ℤ :=
  (Nat.rec (motive := fun _ => ℤ × ℤ) (2, -1) (fun _ pair => (pair.2, -pair.2 - 2 * pair.1)) m).1

noncomputable def de16L : PowerSeries ℤ := 1 + PowerSeries.X + 2 * PowerSeries.X ^ 2

noncomputable def de16S : PowerSeries ℤ := PowerSeries.mk (fun k => if k = 0 then 0 else -de16frob k)

theorem de16frob_rec (n : ℕ) : de16frob (n + 2) = -de16frob (n + 1) - 2 * de16frob n := by
  unfold de16frob
  -- pair recursion
  let F : ℕ → ℤ × ℤ := fun m => Nat.rec (motive := fun _ => ℤ × ℤ) (2, -1) (fun _ pair => (pair.2, -pair.2 - 2 * pair.1)) m
  have hF : ∀ m, F (m + 1) = ((F m).2, -(F m).2 - 2 * (F m).1) := fun m => rfl
  have h1 : ∀ m, (F (m + 1)).1 = (F m).2 := fun m => by rw [hF]
  have h2 : ∀ m, (F (m + 1)).2 = -(F m).2 - 2 * (F m).1 := fun m => by rw [hF]
  show (F (n + 2)).1 = -(F (n + 1)).1 - 2 * (F n).1
  rw [show n + 2 = (n + 1) + 1 from rfl, h1 (n+1), h2 n, h1 n]

theorem de16frob_zero : de16frob 0 = 2 := rfl
theorem de16frob_one : de16frob 1 = -1 := rfl

theorem de16_coeff_L (n : ℕ) : PowerSeries.coeff n de16L = if n = 0 then 1 else if n = 1 then 1 else if n = 2 then 2 else 0 := by
  unfold de16L
  rw [map_add, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X, ← map_ofNat (PowerSeries.C (R := ℤ)) 2,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  split_ifs <;> simp_all

theorem de16_coeff_XL' (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X * (PowerSeries.derivative (R := ℤ)) de16L) =
      if n = 1 then 1 else if n = 2 then 4 else 0 := by
  cases n with
  | zero => simp [PowerSeries.coeff_zero_X_mul]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, de16_coeff_L]
    simp only [Nat.succ_ne_zero, ite_false]
    match n with
    | 0 => norm_num
    | 1 => norm_num
    | (k + 2) =>
      simp

theorem de16_coeff_mul_L (n : ℕ) (f : PowerSeries ℤ) :
    PowerSeries.coeff n (de16L * f) =
      PowerSeries.coeff n f + (if 1 ≤ n then PowerSeries.coeff (n - 1) f else 0) +
        (if 2 ≤ n then 2 * PowerSeries.coeff (n - 2) f else 0) := by
  unfold de16L
  rw [add_mul, add_mul, one_mul, map_add, map_add]
  congr 1
  · congr 1
    cases n with
    | zero => simp
    | succ n =>
      rw [PowerSeries.coeff_succ_X_mul]
      simp
  · rw [mul_assoc, show (2 : PowerSeries ℤ) = PowerSeries.C 2 from (map_ofNat _ 2).symm, PowerSeries.coeff_C_mul]
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs <;> ring

theorem de16_LS : de16L * de16S = PowerSeries.X * (PowerSeries.derivative (R := ℤ)) de16L := by
  ext n
  rw [de16_coeff_mul_L, de16_coeff_XL']
  have hS : ∀ k, PowerSeries.coeff k de16S = if k = 0 then 0 else -de16frob k := fun k => PowerSeries.coeff_mk _ _
  simp_rw [hS]
  match n with
  | 0 => simp
  | 1 => simp [de16frob_one]
  | 2 =>
    have hf2 : de16frob 2 = -3 := by
      have := de16frob_rec 0; rw [de16frob_zero, de16frob_one] at this; linarith
    simp [de16frob_one, hf2]
  | (k + 3) =>
    simp only [show ¬ (k + 3 = 0) by omega, show ¬ (k + 3 - 1 = 0) by omega, show ¬ (k + 3 - 2 = 0) by omega,
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, ite_false, ite_true,
      show ¬ (k + 3 = 1) by omega, show ¬ (k + 3 = 2) by omega]
    have := de16frob_rec (k + 1)
    rw [show k + 1 + 2 = k + 3 by omega, show k + 1 + 1 = k + 3 - 1 by omega, show k + 3 - 2 = k + 1 by omega] at *
    linarith

noncomputable def de16Q (m : ℕ) : PowerSeries ℤ := ∏ P ∈ de16Irr m, de16QP P
noncomputable def de16G (m : ℕ) : PowerSeries ℤ := ∏ P ∈ de16Irr m, de16GP P

noncomputable def de16Lser : PowerSeries ℤ := PowerSeries.mk (fun d => de16A d)

theorem de16_coeff_Lser (d : ℕ) : PowerSeries.coeff d de16Lser = de16A d := PowerSeries.coeff_mk _ _

theorem de16_Lser_eq : de16Lser = de16L := by
  ext d
  rw [de16_coeff_Lser, de16_coeff_L]
  match d with
  | 0 => simp [de16_A_zero]
  | 1 => simp [de16_A_one]
  | 2 => simp [de16_A_two]
  | (k + 3) => rw [de16_A_ge_three _ (by omega)]; simp

theorem de16_LQ_coeff (m d : ℕ) (hd : d ≤ m) :
    PowerSeries.coeff d (de16L * de16Q m) = if d = 0 then 1 else 0 := by
  have hagree : ∀ k ≤ m, PowerSeries.coeff k de16L = PowerSeries.coeff k (de16G m) := by
    intro k hk
    rw [← de16_Lser_eq, de16_coeff_Lser]
    exact de16_A_eq_coeff m k hk
  have hmul : PowerSeries.coeff d (de16L * de16Q m) = PowerSeries.coeff d (de16G m * de16Q m) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    intro p hp
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    rw [hagree p.1 (by omega)]
  rw [hmul, mul_comm, de16Q, de16G, de16_Q_prod_G, PowerSeries.coeff_one]

-- derivative of product
theorem de16_deriv_prod {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℤ) :
    PowerSeries.derivative (R := ℤ) (∏ i ∈ s, f i) =
      ∑ i ∈ s, PowerSeries.derivative (R := ℤ) (f i) * ∏ j ∈ s.erase i, f j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, Finset.sum_insert ha, Finset.erase_insert ha]
    simp only [smul_eq_mul]
    have h1 : f a * ∑ i ∈ s, PowerSeries.derivative (R := ℤ) (f i) * ∏ j ∈ s.erase i, f j =
        ∑ i ∈ s, PowerSeries.derivative (R := ℤ) (f i) * ∏ j ∈ (insert a s).erase i, f j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hia : i ≠ a := fun h => ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne (Ne.symm hia), Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
      ring
    have h2 : (∏ j ∈ s, f j) * PowerSeries.derivative (R := ℤ) (f a) =
        PowerSeries.derivative (R := ℤ) (f a) * ∏ j ∈ s, f j := mul_comm _ _
    rw [h1, h2]
    ring

noncomputable def de16T (m : ℕ) : PowerSeries ℤ :=
  ∑ P ∈ de16Irr m, (P.natDegree : ℤ) • ((PowerSeries.C (de16chi P) * PowerSeries.X ^ P.natDegree) * de16GP P)

theorem de16_QT (m : ℕ) :
    de16Q m * de16T m = - (PowerSeries.X * PowerSeries.derivative (R := ℤ) (de16Q m)) := by
  unfold de16T de16Q
  rw [Finset.mul_sum, de16_deriv_prod, Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro P hP
  have hdeg := de16_deg_pos hP
  have hQ : (∏ R ∈ de16Irr m, de16QP R) = de16QP P * ∏ R ∈ (de16Irr m).erase P, de16QP R :=
    (Finset.mul_prod_erase _ _ hP).symm
  have hder : PowerSeries.X * PowerSeries.derivative (R := ℤ) (de16QP P) =
      - ((P.natDegree : ℤ) • (PowerSeries.C (de16chi P) * PowerSeries.X ^ P.natDegree)) := by
    unfold de16QP
    simp only [map_sub, Derivation.map_one_eq_zero, zero_sub]
    rw [Derivation.leibniz]
    simp only [smul_eq_mul, PowerSeries.derivative_C, mul_zero]
    rw [PowerSeries.derivative_pow]
    obtain ⟨e, he⟩ : ∃ e, P.natDegree = e + 1 := ⟨P.natDegree - 1, by omega⟩
    rw [he]
    simp only [Nat.add_sub_cancel, mul_neg]
    rw [pow_succ]
    rw [zsmul_eq_mul]
    push_cast
    simp only [PowerSeries.derivative_X, mul_one]
    ring
  rw [hQ]
  have hunit := de16_QP_GP hP
  have lhs : de16QP P * (∏ R ∈ (de16Irr m).erase P, de16QP R) *
      ((P.natDegree : ℤ) • ((PowerSeries.C (de16chi P) * PowerSeries.X ^ P.natDegree) * de16GP P)) =
      (P.natDegree : ℤ) • ((PowerSeries.C (de16chi P) * PowerSeries.X ^ P.natDegree) *
        ∏ R ∈ (de16Irr m).erase P, de16QP R) := by
    simp only [zsmul_eq_mul]
    calc _ = ((P.natDegree : ℤ) • (1 : PowerSeries ℤ)) * ((de16QP P * de16GP P) * ((PowerSeries.C (de16chi P) * PowerSeries.X ^ P.natDegree) *
        ∏ R ∈ (de16Irr m).erase P, de16QP R)) := by simp only [zsmul_eq_mul]; ring
      _ = _ := by rw [hunit]; simp only [zsmul_eq_mul]; ring
  have rhs : PowerSeries.X * (PowerSeries.derivative (R := ℤ) (de16QP P) * ∏ R ∈ (de16Irr m).erase P, de16QP R) =
      -((P.natDegree : ℤ) • ((PowerSeries.C (de16chi P) * PowerSeries.X ^ P.natDegree) *
        ∏ R ∈ (de16Irr m).erase P, de16QP R)) := by
    rw [← mul_assoc, hder]
    simp only [zsmul_eq_mul]
    ring
  rw [lhs, ← neg_eq_iff_eq_neg.mpr rhs]
  congr 2
  ring
  congr!

theorem de16_coeff_eq_of_agree {f g h : PowerSeries ℤ} {m : ℕ}
    (hfg : ∀ k ≤ m, PowerSeries.coeff k f = PowerSeries.coeff k g) :
    PowerSeries.coeff m (f * h) = PowerSeries.coeff m (g * h) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [HasAntidiagonal.mem_antidiagonal] at hp
  rw [hfg p.1 (by omega)]

theorem de16_ST (m : ℕ) (hm : 1 ≤ m) :
    PowerSeries.coeff m de16S = PowerSeries.coeff m (de16T m) := by
  have hLQ : ∀ k ≤ m, PowerSeries.coeff k (de16L * de16Q m) = PowerSeries.coeff k (1 : PowerSeries ℤ) := by
    intro k hk
    rw [de16_LQ_coeff m k hk, PowerSeries.coeff_one]
  have hmain : de16L * de16Q m * (de16S - de16T m) =
      PowerSeries.X * PowerSeries.derivative (R := ℤ) (de16L * de16Q m) := by
    have h1 : de16L * de16S = PowerSeries.X * PowerSeries.derivative (R := ℤ) de16L := de16_LS
    have h2 := de16_QT m
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    linear_combination (de16Q m) * h1 - de16L * h2
  have lhs : PowerSeries.coeff m (de16L * de16Q m * (de16S - de16T m)) =
      PowerSeries.coeff m (de16S - de16T m) := by
    rw [de16_coeff_eq_of_agree (g := 1) hLQ, one_mul]
  have rhs : PowerSeries.coeff m (PowerSeries.X * PowerSeries.derivative (R := ℤ) (de16L * de16Q m)) = 0 := by
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, de16_LQ_coeff (n + 1) (n + 1) le_rfl,
      ite_eq_right (Nat.succ_ne_zero n)]
    simp
  have := congrArg (PowerSeries.coeff m) hmain
  rw [lhs, rhs, map_sub] at this
  linarith

theorem de16_pow_shift {c : ℤ} {d k : ℕ} (hd : 1 ≤ d) (hdvd : d ∣ k) (hle : d ≤ k) :
    c * c ^ ((k - d) / d) = c ^ (k / d) := by
  obtain ⟨t, ht⟩ := hdvd
  have ht1 : 1 ≤ t := by
    rcases t with _ | t
    · simp at ht; omega
    · omega
  rw [ht, Nat.mul_div_cancel_left _ (by omega),
    show d * t - d = d * (t - 1) by rw [Nat.mul_sub, mul_one],
    Nat.mul_div_cancel_left _ (by omega), ← pow_succ', Nat.sub_add_cancel ht1]

theorem de16_coeff_T (m : ℕ) (hm : 1 ≤ m) :
    PowerSeries.coeff m (de16T m) =
      ∑ P ∈ de16Irr m, if P.natDegree ∣ m then (P.natDegree : ℤ) * de16chi P ^ (m / P.natDegree) else 0 := by
  unfold de16T
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro P hP
  have hdeg := de16_deg_pos hP
  rw [map_zsmul, zsmul_eq_mul]
  push_cast
  rw [show PowerSeries.C (de16chi P) * PowerSeries.X ^ P.natDegree * de16GP P =
      PowerSeries.C (de16chi P) * (PowerSeries.X ^ P.natDegree * de16GP P) by ring]
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  by_cases hle : P.natDegree ≤ m
  · rw [ite_eq_left hle, de16_coeff_GP]
    by_cases hdvd : P.natDegree ∣ m
    · have hdvd' : P.natDegree ∣ (m - P.natDegree) := Nat.dvd_sub hdvd (dvd_refl _)
      rw [ite_eq_left hdvd', ite_eq_left hdvd, de16_pow_shift hdeg hdvd hle]
    · have hdvd' : ¬ P.natDegree ∣ (m - P.natDegree) := by
        intro h
        apply hdvd
        have := Nat.dvd_add h (dvd_refl P.natDegree)
        rwa [Nat.sub_add_cancel hle] at this
      rw [ite_eq_right hdvd', ite_eq_right hdvd]
      ring
  · rw [ite_eq_right hle]
    have hdvd : ¬ P.natDegree ∣ m := fun h => hle (Nat.le_of_dvd (by omega) h)
    rw [ite_eq_right hdvd]
    ring


noncomputable def de16tr {K : Type*} [Field K] (m : ℕ) (w : K) : K := ∑ i ∈ Finset.range m, w ^ (2 ^ i : ℕ)

theorem de16_pow_card {K : Type*} [Field K] [Fintype K] (m : ℕ) (hcard : Fintype.card K = 2 ^ m) (w : K) : w ^ (2 ^ m) = w := by
  rw [← hcard]; exact FiniteField.pow_card w

theorem de16_add_pow_two {K : Type*} [Field K] [CharP K 2] (a b : K) (i : ℕ) : (a + b) ^ (2 ^ i) = a ^ (2 ^ i) + b ^ (2 ^ i) :=
  add_pow_expChar_pow a b 2 i

theorem de16_tr_add {K : Type*} [Field K] [CharP K 2] (m : ℕ) (a b : K) : de16tr m (a + b) = de16tr m a + de16tr m b := by
  unfold de16tr
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => de16_add_pow_two a b i)

theorem de16_tr_sq {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra (ZMod 2) K] (m : ℕ) (hcard : Fintype.card K = 2 ^ m) (w : K) :
    de16tr m w ^ 2 = de16tr m w := by
  unfold de16tr
  rw [sum_pow_char]
  -- sum (w^(2^i))^2 = sum w^(2^(i+1))
  have h : ∀ i, (w ^ (2 ^ i : ℕ)) ^ 2 = w ^ (2 ^ (i + 1) : ℕ) := by
    intro i; rw [← pow_mul, pow_succ]
  simp_rw [h]
  -- reindex
  have := Finset.sum_range_succ' (fun i => w ^ (2 ^ i : ℕ)) m
  have h2 := Finset.sum_range_succ (fun i => w ^ (2 ^ i : ℕ)) m
  -- sum_{i<m} w^(2^(i+1)) + w^(2^0) = sum_{i<m} w^(2^i) + w^(2^m)
  have h0 : w ^ (2 ^ 0 : ℕ) = w := by simp
  have hm : w ^ (2 ^ m : ℕ) = w := de16_pow_card m hcard w
  have e1 : ∑ i ∈ Finset.range m, w ^ (2 ^ (i + 1) : ℕ) + w ^ (2 ^ 0 : ℕ) = ∑ i ∈ Finset.range m, w ^ (2 ^ i : ℕ) + w ^ (2 ^ m : ℕ) := by
    rw [← this, h2]
  rw [h0, hm] at e1
  exact add_right_cancel e1

theorem de16_tr_cases {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra (ZMod 2) K] (m : ℕ) (hcard : Fintype.card K = 2 ^ m) (w : K) :
    de16tr m w = 0 ∨ de16tr m w = 1 := by
  have h := de16_tr_sq m hcard w
  have : de16tr m w * (de16tr m w - 1) = 0 := by
    have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
    linear_combination h
  rcases mul_eq_zero.mp this with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)


@[reducible] noncomputable def de16dec {α : Sort*} (p : α → Prop) : ∀ a, Decidable (p a) := fun _ => Classical.propDecidable _
noncomputable def de16psi {K : Type*} [Field K] (m : ℕ) (w : K) : ℤ := @ite _ (de16tr m w = 0) (de16dec (fun w => de16tr m w = 0) w) 1 (-1)

theorem de16_tr_zero (m : ℕ) {K : Type*} [Field K] : de16tr m (0 : K) = 0 := by
  unfold de16tr
  apply Finset.sum_eq_zero
  intro i _
  exact zero_pow (by positivity)

theorem de16psi_zero (m : ℕ) {K : Type*} [Field K] : de16psi m (0 : K) = 1 := by
  unfold de16psi; exact ite_eq_left_of_eq_true _ _ (eq_true (de16_tr_zero m))

theorem de16psi_eq_one {K : Type*} [Field K] (m : ℕ) (w : K) (h : de16tr m w = 0) : de16psi m w = 1 := by
  unfold de16psi; exact ite_eq_left_of_eq_true _ _ (eq_true h)
theorem de16psi_eq_neg {K : Type*} [Field K] (m : ℕ) (w : K) (h : de16tr m w ≠ 0) : de16psi m w = -1 := by
  unfold de16psi; exact ite_eq_right_of_eq_false _ _ (eq_false h)

theorem de16psi_mul {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra (ZMod 2) K] (m : ℕ)
    (hcard : Fintype.card K = 2 ^ m) (a b : K) :
    de16psi m (a + b) = de16psi m a * de16psi m b := by
  have hchar : (2 : K) = 0 := CharP.cast_eq_zero K 2
  rcases de16_tr_cases m hcard a with ha | ha <;> rcases de16_tr_cases m hcard b with hb | hb
  · rw [de16psi_eq_one m a ha, de16psi_eq_one m b hb, de16psi_eq_one m (a + b) (by rw [de16_tr_add, ha, hb, add_zero])]; ring
  · rw [de16psi_eq_one m a ha, de16psi_eq_neg m b (by rw [hb]; exact one_ne_zero),
      de16psi_eq_neg m (a + b) (by rw [de16_tr_add, ha, hb, zero_add]; exact one_ne_zero)]; ring
  · rw [de16psi_eq_neg m a (by rw [ha]; exact one_ne_zero), de16psi_eq_one m b hb,
      de16psi_eq_neg m (a + b) (by rw [de16_tr_add, ha, hb, add_zero]; exact one_ne_zero)]; ring
  · rw [de16psi_eq_neg m a (by rw [ha]; exact one_ne_zero), de16psi_eq_neg m b (by rw [hb]; exact one_ne_zero),
      de16psi_eq_one m (a + b) (by rw [de16_tr_add, ha, hb, ← two_mul, hchar, zero_mul])]; ring

theorem de16_exists_tr_ne {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra (ZMod 2) K] (m : ℕ)
    (hm : 1 ≤ m) (hcard : Fintype.card K = 2 ^ m) : ∃ a : K, de16tr m a ≠ 0 := by
  by_contra h
  push Not at h
  let p : K[X] := ∑ i ∈ Finset.range m, X ^ (2 ^ i : ℕ)
  have hp_eval : ∀ w : K, p.eval w = de16tr m w := by
    intro w
    unfold de16tr p
    rw [eval_finsetSum]
    simp
  have hp0 : p ≠ 0 := by
    intro h0
    have hc := congrArg (fun q : K[X] => q.coeff (2 ^ (m - 1))) h0
    simp only [coeff_zero] at hc
    unfold p at hc
    rw [finsetSum_coeff] at hc
    rw [Finset.sum_eq_single (m - 1)] at hc
    · simp at hc
    · intro i hi hne
      rw [coeff_X_pow, ite_eq_right]
      intro heq
      apply hne
      have := Nat.pow_right_injective (by norm_num : 2 ≤ 2) heq.symm
      omega
    · intro hnot
      exfalso; apply hnot
      rw [Finset.mem_range]; omega
  have hdeg : p.natDegree < Fintype.card K := by
    rw [hcard]
    have : p.natDegree ≤ 2 ^ (m - 1) := by
      unfold p
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro i hi
      rw [natDegree_X_pow]
      rw [Finset.mem_range] at hi
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2 ^ (m - 1) < 2 ^ m := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hroots : Fintype.card K ≤ p.natDegree := by
    have hsub : (Finset.univ : Finset K) ⊆ p.roots.toFinset := by
      intro w _
      rw [Multiset.mem_toFinset, mem_roots hp0, IsRoot.def, hp_eval]
      exact h w
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_univ] at h1
    exact le_trans h1 (le_trans (Multiset.toFinset_card_le _) (card_roots' p))
  omega

theorem de16_sum_psi {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra (ZMod 2) K] (m : ℕ)
    (hm : 1 ≤ m) (hcard : Fintype.card K = 2 ^ m) : ∑ w : K, de16psi m w = 0 := by
  obtain ⟨a, ha⟩ := de16_exists_tr_ne m hm hcard
  have hshift : ∑ w : K, de16psi m (w + a) = ∑ w : K, de16psi m w :=
    Fintype.sum_bijective (fun w => w + a) (⟨add_left_injective a, Finite.surjective_of_injective (add_left_injective a)⟩) _ _ (fun _ => rfl)
  have hneg : ∑ w : K, de16psi m (w + a) = - ∑ w : K, de16psi m w := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro w _
    rw [de16psi_mul m hcard, de16psi_eq_neg m a ha, mul_neg_one]
  linarith

theorem de16_count_eq {K : Type*} [Field K] [Fintype K] (m : ℕ) :
    Nat.card { w : K // w ≠ 0 ∧ de16tr m w = 0 ∧ de16tr m (w⁻¹) = 0 } =
      ((Finset.univ.erase (0 : K)).filter (fun w => de16tr m w = 0 ∧ de16tr m (w⁻¹) = 0)).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext w
  simp [Finset.mem_filter]

theorem de16_psi_factor {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra (ZMod 2) K] (m : ℕ)
    (_hcard : Fintype.card K = 2 ^ m) (w : K) :
    (1 + de16psi m w) * (1 + de16psi m w⁻¹) =
      if de16tr m w = 0 ∧ de16tr m w⁻¹ = 0 then 4 else 0 := by
  by_cases h1 : de16tr m w = 0 <;> by_cases h2 : de16tr m w⁻¹ = 0
  · rw [de16psi_eq_one m w h1, de16psi_eq_one m w⁻¹ h2, ite_eq_left ⟨h1, h2⟩]; ring
  · rw [de16psi_eq_one m w h1, de16psi_eq_neg m w⁻¹ h2, ite_eq_right (fun h => h2 h.2)]; ring
  · rw [de16psi_eq_neg m w h1, ite_eq_right (fun h => h1 h.1)]; ring
  · rw [de16psi_eq_neg m w h1, ite_eq_right (fun h => h1 h.1)]; ring

theorem de16_sum_erase_psi {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra (ZMod 2) K] (m : ℕ)
    (hm : 1 ≤ m) (hcard : Fintype.card K = 2 ^ m) :
    ∑ w ∈ Finset.univ.erase (0 : K), de16psi m w = -1 := by
  have := Finset.sum_erase_add (Finset.univ : Finset K) (de16psi m) (Finset.mem_univ (0 : K))
  rw [de16_sum_psi m hm hcard, de16psi_zero] at this
  linarith

theorem de16_sum_erase_psi_inv {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra (ZMod 2) K] (m : ℕ)
    (hm : 1 ≤ m) (hcard : Fintype.card K = 2 ^ m) :
    ∑ w ∈ Finset.univ.erase (0 : K), de16psi m w⁻¹ = -1 := by
  rw [← de16_sum_erase_psi m hm hcard]
  apply Finset.sum_nbij (fun w => w⁻¹)
  · intro w hw
    rw [Finset.mem_erase] at hw
    rw [Finset.mem_erase]
    exact ⟨inv_ne_zero hw.1, Finset.mem_univ _⟩
  · intro w hw v hv h
    have := congrArg (fun x : K => x⁻¹) h
    simpa using this
  · intro w hw
    rw [Finset.mem_coe, Finset.mem_erase] at hw
    refine ⟨w⁻¹, ?_, inv_inv w⟩
    rw [Finset.mem_coe, Finset.mem_erase]
    exact ⟨inv_ne_zero hw.1, Finset.mem_univ _⟩
  · intro w _
    rfl

theorem de16_step1 {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra (ZMod 2) K] (m : ℕ)
    (hm : 1 ≤ m) (hcard : Fintype.card K = 2 ^ m) :
    4 * (Nat.card { w : K // w ≠ 0 ∧ de16tr m w = 0 ∧ de16tr m (w⁻¹) = 0 } : ℤ) =
      (2 : ℤ) ^ m - 3 + ∑ w ∈ Finset.univ.erase (0 : K), de16psi m (w + w⁻¹) := by
  rw [de16_count_eq]
  have hsum : ∑ w ∈ Finset.univ.erase (0 : K), (1 + de16psi m w) * (1 + de16psi m w⁻¹) =
      4 * (((Finset.univ.erase (0 : K)).filter (fun w => de16tr m w = 0 ∧ de16tr m (w⁻¹) = 0)).card : ℤ) := by
    simp_rw [de16_psi_factor m hcard]
    rw [← Finset.sum_filter]
    simp [mul_comm]
  rw [← hsum]
  have hexp : ∀ w : K, (1 + de16psi m w) * (1 + de16psi m w⁻¹) =
      1 + de16psi m w + de16psi m w⁻¹ + de16psi m (w + w⁻¹) := by
    intro w
    have hmul : de16psi m w * de16psi m w⁻¹ = de16psi m (w + w⁻¹) := (de16psi_mul m hcard w w⁻¹).symm
    linarith [hmul]
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [de16_sum_erase_psi m hm hcard, de16_sum_erase_psi_inv m hm hcard]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
  push_cast [Nat.one_le_pow m 2 (by norm_num)]
  ring

noncomputable def de16mp {K : Type*} [Field K] [CharP K 2] [Algebra (ZMod 2) K] (w : K) : (ZMod 2)[X] := minpoly (ZMod 2) w

theorem de16_finrank {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra (ZMod 2) K] (m : ℕ)
    (hcard : Fintype.card K = 2 ^ m) : Module.finrank (ZMod 2) K = m := by
  have h := FiniteField.pow_finrank_eq_card 2 K
  rw [hcard] at h
  exact Nat.pow_right_injective (by norm_num) h

theorem de16_mp_props {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra (ZMod 2) K] (m : ℕ)
    (hcard : Fintype.card K = 2 ^ m) (w : K) (hw : w ≠ 0) :
    de16mp w ∈ de16Irr m ∧ aeval w (de16mp w) = 0 ∧ (de16mp w).natDegree ∣ m := by
  have hint : IsIntegral (ZMod 2) w := IsIntegral.of_finite _ _
  have hmon : (de16mp w).Monic := minpoly.monic hint
  have hirr : Irreducible (de16mp w) := minpoly.irreducible hint
  have hne : de16mp w ≠ X := by
    intro h
    have := minpoly.aeval (ZMod 2) w
    unfold de16mp at h
    rw [h, aeval_X] at this
    exact hw this
  have hc : (de16mp w).coeff 0 = 1 := by
    have h0 := minpoly.coeff_zero_ne_zero hint hw
    rcases de16_zmod2 ((de16mp w).coeff 0) with h | h
    · exact absurd h h0
    · exact h
  have hdvd : (de16mp w).natDegree ∣ m := by
    have h1 : Module.finrank (ZMod 2) (IntermediateField.adjoin (ZMod 2) {w}) = (de16mp w).natDegree :=
      IntermediateField.adjoin.finrank hint
    have h2 := Module.finrank_mul_finrank (ZMod 2) (IntermediateField.adjoin (ZMod 2) {w}) K
    rw [h1, de16_finrank m hcard] at h2
    exact ⟨_, h2.symm⟩
  refine ⟨?_, minpoly.aeval _ _, hdvd⟩
  rw [de16_mem_Irr]
  exact ⟨hirr, hmon, hne, hc, le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero (by rintro rfl; have := Fintype.one_lt_card (α := K); rw [hcard] at this; simp at this)) hdvd) le_rfl⟩

theorem de16_roots_mp {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra (ZMod 2) K] (m : ℕ)
    (hcard : Fintype.card K = 2 ^ m) (P : (ZMod 2)[X]) (hP : P ∈ de16Irr m) (hdvd : P.natDegree ∣ m) :
    ((Finset.univ.erase (0 : K)).filter (fun w => de16mp w = P)).card = P.natDegree ∧
    ∀ w ∈ (Finset.univ.erase (0 : K)).filter (fun w => de16mp w = P), aeval w P = 0 := by
  obtain ⟨hirr, hmon, hPX, hc, hdm⟩ := (de16_mem_Irr m P).mp hP
  have hint : ∀ w : K, IsIntegral (ZMod 2) w := fun w => IsIntegral.of_finite _ _
  -- roots equal to filter
  have hset : (Finset.univ.erase (0 : K)).filter (fun w => de16mp w = P) =
      (P.map (algebraMap (ZMod 2) K)).roots.toFinset := by
    ext w
    rw [Finset.mem_filter, Finset.mem_erase, Multiset.mem_toFinset]
    constructor
    · rintro ⟨⟨hw0, _⟩, hmp⟩
      have hP0 : P ≠ 0 := hmon.ne_zero
      rw [mem_roots (fun h => hP0 ((Polynomial.map_eq_zero_iff (FaithfulSMul.algebraMap_injective (ZMod 2) K)).mp h))]
      rw [IsRoot.def, eval_map_algebraMap, ← hmp]
      exact minpoly.aeval _ _
    · intro hw
      have hP0 : P.map (algebraMap (ZMod 2) K) ≠ 0 := by
        exact fun h => hmon.ne_zero ((Polynomial.map_eq_zero_iff (FaithfulSMul.algebraMap_injective (ZMod 2) K)).mp h)
      rw [mem_roots hP0, IsRoot.def, eval_map_algebraMap] at hw
      have hmp : de16mp w = P := (minpoly.eq_of_irreducible_of_monic hirr hw hmon).symm
      have hw0 : w ≠ 0 := by
        intro h0
        rw [h0] at hmp
        unfold de16mp at hmp
        rw [minpoly.zero] at hmp
        exact hPX hmp.symm
      exact ⟨⟨hw0, Finset.mem_univ _⟩, hmp⟩
  refine ⟨?_, ?_⟩
  · rw [hset]
    have hdvdX : P ∣ (X ^ (2 ^ m) - X : (ZMod 2)[X]) := by
      have h := (hirr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := m)).mp
      rw [Nat.card_zmod] at h
      exact h hdvd
    have hmapdvd : P.map (algebraMap (ZMod 2) K) ∣ ((X ^ (2 ^ m) - X : (ZMod 2)[X]).map (algebraMap (ZMod 2) K)) :=
      Polynomial.map_dvd _ hdvdX
    have hsplitsAll : ((X ^ (2 ^ m) - X : (ZMod 2)[X]).map (algebraMap (ZMod 2) K)).Splits := by
      have := FiniteField.splits_X_pow_nat_card_sub_X (K := K) (p := 2)
      rwa [Nat.card_eq_fintype_card, hcard] at this
    have hne : ((X ^ (2 ^ m) - X : (ZMod 2)[X]).map (algebraMap (ZMod 2) K)) ≠ 0 := by
      rw [Ne, Polynomial.map_eq_zero_iff (FaithfulSMul.algebraMap_injective (ZMod 2) K)]
      have := FiniteField.X_pow_card_pow_sub_X_ne_zero (K' := ZMod 2) (p := 2) (n := m) (by rintro rfl; have := Fintype.one_lt_card (α := K); rw [hcard] at this; simp at this) (by norm_num)
      exact this
    have hsplits : (P.map (algebraMap (ZMod 2) K)).Splits := Splits.of_dvd hsplitsAll hne hmapdvd
    rw [Multiset.toFinset_card_of_nodup, splits_iff_card_roots.mp hsplits, natDegree_map]
    -- nodup from separable
    have hsep : P.Separable := PerfectField.separable_of_irreducible hirr
    exact nodup_roots (hsep.map)
  · intro w hw
    rw [hset] at hw
    rw [Multiset.mem_toFinset] at hw
    have hP0 : P.map (algebraMap (ZMod 2) K) ≠ 0 := by
      rw [Ne, Polynomial.map_eq_zero_iff (FaithfulSMul.algebraMap_injective (ZMod 2) K)]
      exact hmon.ne_zero
    rw [mem_roots hP0, IsRoot.def, eval_map_algebraMap] at hw
    exact hw

theorem de16_aeval_pow {K : Type*} [Field K] [CharP K 2] [Algebra (ZMod 2) K] (P : (ZMod 2)[X]) (w : K)
    (h : aeval w P = 0) (i : ℕ) : aeval (w ^ (2 ^ i)) P = 0 := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    have := congrArg (fun x : K => x ^ 2) ih
    rw [zero_pow two_ne_zero] at this
    -- frobenius on aeval
    have hf : (aeval (w ^ (2 ^ i)) P) ^ 2 = aeval ((w ^ (2 ^ i)) ^ 2) P := by
      rw [aeval_def, aeval_def]
      rw [eval₂_eq_sum_range, eval₂_eq_sum_range, sum_pow_char]
      apply Finset.sum_congr rfl
      intro n _
      rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
      congr 1
      rcases de16_zmod2 (P.coeff n) with h | h <;> rw [h] <;> simp
    rw [hf] at this
    rw [← pow_mul, ← pow_succ] at this
    exact this

theorem de16_pow_two_pow_deg {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra (ZMod 2) K]
    (w : K) : w ^ (2 ^ (de16mp w).natDegree) = w := by
  have hint : IsIntegral (ZMod 2) w := IsIntegral.of_finite _ _
  have hirr : Irreducible (de16mp w) := minpoly.irreducible hint
  have hpos : (de16mp w).natDegree ≠ 0 := (minpoly.natDegree_pos hint).ne'
  have hdvd : de16mp w ∣ (X ^ (2 ^ (de16mp w).natDegree) - X : (ZMod 2)[X]) := by
    have h := (hirr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := (de16mp w).natDegree)).mp
    rw [Nat.card_zmod] at h
    exact h dvd_rfl
  obtain ⟨q, hq⟩ := hdvd
  have := congrArg (aeval w) hq
  rw [aeval_mul, show aeval w (de16mp w) = 0 from minpoly.aeval _ _] at this
  simp only [zero_mul, map_sub, map_pow, aeval_X] at this
  exact sub_eq_zero.mp this

theorem de16_conj_lt {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra (ZMod 2) K]
    (w : K) (i j : ℕ) (hj : j < (de16mp w).natDegree) (hlt : i < j)
    (hij : w ^ (2 ^ i) = w ^ (2 ^ j)) : False := by
  set d := (de16mp w).natDegree with hd
  have hdpos : 1 ≤ d := Nat.pos_of_ne_zero (minpoly.natDegree_pos (IsIntegral.of_finite _ _)).ne'
  set k := d - (j - i) with hk
  have hk1 : 1 ≤ k := by omega
  have hkd : k < d := by omega
  have hpow : w ^ (2 ^ k) = w := by
    have h1 : (w ^ (2 ^ i)) ^ (2 ^ (d - j)) = (w ^ (2 ^ j)) ^ (2 ^ (d - j)) := by rw [hij]
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add] at h1
    have e1 : i + (d - j) = k := by omega
    have e2 : j + (d - j) = d := by omega
    rw [e1, e2, de16_pow_two_pow_deg w] at h1
    exact h1
  have hroot : aeval w (X ^ (2 ^ k) - X : (ZMod 2)[X]) = 0 := by
    simp [hpow]
  have hdvd : de16mp w ∣ (X ^ (2 ^ k) - X : (ZMod 2)[X]) := minpoly.dvd _ _ hroot
  have hirr : Irreducible (de16mp w) := minpoly.irreducible (IsIntegral.of_finite _ _)
  have hdk := (hirr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := k)).mpr (by rwa [Nat.card_zmod])
  have := Nat.le_of_dvd (by omega) hdk
  omega

theorem de16_conj_inj {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra (ZMod 2) K]
    (w : K) :
    Set.InjOn (fun i : ℕ => w ^ (2 ^ i)) (Finset.range (de16mp w).natDegree) := by
  intro i hi j hj hij
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  simp only at hij
  rcases lt_trichotomy i j with h | h | h
  · exact (de16_conj_lt w i j hj h hij).elim
  · exact h
  · exact (de16_conj_lt w j i hi h hij.symm).elim

theorem de16_conj_roots {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra (ZMod 2) K]
    (m : ℕ) (hcard : Fintype.card K = 2 ^ m) (w : K) (hw : w ≠ 0) :
    (Finset.range (de16mp w).natDegree).image (fun i => w ^ (2 ^ i)) =
      (Finset.univ.erase (0 : K)).filter (fun v => de16mp v = de16mp w) := by
  have hprops := de16_mp_props m hcard w hw
  have hroots := de16_roots_mp m hcard (de16mp w) hprops.1 hprops.2.2
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    rw [Finset.mem_image] at hv
    obtain ⟨i, hi, rfl⟩ := hv
    rw [Finset.mem_filter, Finset.mem_erase]
    have hae : aeval (w ^ (2 ^ i)) (de16mp w) = 0 := de16_aeval_pow _ _ hprops.2.1 i
    have hint : IsIntegral (ZMod 2) (w ^ (2 ^ i)) := IsIntegral.of_finite _ _
    have hirr : Irreducible (de16mp w) := ((de16_mem_Irr m _).mp hprops.1).1
    have hmon : (de16mp w).Monic := ((de16_mem_Irr m _).mp hprops.1).2.1
    have hmp : de16mp (w ^ (2 ^ i)) = de16mp w := (minpoly.eq_of_irreducible_of_monic hirr hae hmon).symm
    have hv0 : w ^ (2 ^ i) ≠ 0 := pow_ne_zero _ hw
    exact ⟨⟨hv0, Finset.mem_univ _⟩, hmp⟩
  · rw [hroots.1, Finset.card_image_of_injOn (de16_conj_inj w), Finset.card_range]

theorem de16_sum_conj {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra (ZMod 2) K]
    (m : ℕ) (hcard : Fintype.card K = 2 ^ m) (w : K) (hw : w ≠ 0) :
    ∑ i ∈ Finset.range (de16mp w).natDegree, w ^ (2 ^ i) =
      algebraMap (ZMod 2) K ((de16mp w).coeff ((de16mp w).natDegree - 1)) := by
  have hprops := de16_mp_props m hcard w hw
  obtain ⟨hirr, hmon, hPX, hc, hdm⟩ := (de16_mem_Irr m _).mp hprops.1
  have hroots := de16_roots_mp m hcard (de16mp w) hprops.1 hprops.2.2
  have hset := de16_conj_roots m hcard w hw
  -- roots of mapped polynomial
  have hP0 : (de16mp w).map (algebraMap (ZMod 2) K) ≠ 0 := by
    exact fun h => hmon.ne_zero ((Polynomial.map_eq_zero_iff (FaithfulSMul.algebraMap_injective (ZMod 2) K)).mp h)
  have hsplits : ((de16mp w).map (algebraMap (ZMod 2) K)).Splits := by
    -- same argument as earlier, reuse card
    rw [splits_iff_card_roots, natDegree_map]
    have hcardroots := hroots.1
    -- card of toFinset = card roots if nodup
    have hsep : (de16mp w).Separable := PerfectField.separable_of_irreducible hirr
    have hnodup : ((de16mp w).map (algebraMap (ZMod 2) K)).roots.Nodup := nodup_roots hsep.map
    have hset2 : (Finset.univ.erase (0 : K)).filter (fun v => de16mp v = de16mp w) =
        ((de16mp w).map (algebraMap (ZMod 2) K)).roots.toFinset := by
      ext v
      rw [Finset.mem_filter, Finset.mem_erase, Multiset.mem_toFinset]
      constructor
      · rintro ⟨⟨hv0, _⟩, hmp⟩
        rw [mem_roots hP0, IsRoot.def, eval_map_algebraMap, ← hmp]
        exact minpoly.aeval _ _
      · intro hv
        rw [mem_roots hP0, IsRoot.def, eval_map_algebraMap] at hv
        have hmp : de16mp v = de16mp w := (minpoly.eq_of_irreducible_of_monic hirr hv hmon).symm
        have hv0 : v ≠ 0 := by
          intro h0
          rw [h0] at hmp
          unfold de16mp at hmp
          rw [minpoly.zero] at hmp
          exact hPX hmp.symm
        exact ⟨⟨hv0, Finset.mem_univ _⟩, hmp⟩
    rw [← Multiset.toFinset_card_of_nodup hnodup, ← hset2, hcardroots]
  have hmonmap : ((de16mp w).map (algebraMap (ZMod 2) K)).Monic := hmon.map _
  have hnc := hsplits.nextCoeff_eq_neg_sum_roots_of_monic hmonmap
  rw [CharTwo.neg_eq] at hnc
  -- nextCoeff
  have hdpos : (de16mp w).natDegree ≠ 0 := (hirr.natDegree_pos).ne'
  have hnext : ((de16mp w).map (algebraMap (ZMod 2) K)).nextCoeff =
      algebraMap (ZMod 2) K ((de16mp w).coeff ((de16mp w).natDegree - 1)) := by
    unfold Polynomial.nextCoeff
    rw [natDegree_map, ite_eq_right hdpos, coeff_map]
  rw [hnext] at hnc
  rw [hnc]
  -- sum of roots = sum over image
  have hnodup : ((de16mp w).map (algebraMap (ZMod 2) K)).roots.Nodup :=
    nodup_roots (PerfectField.separable_of_irreducible hirr).map
  have hset2 : ((de16mp w).map (algebraMap (ZMod 2) K)).roots.toFinset =
      (Finset.range (de16mp w).natDegree).image (fun i => w ^ (2 ^ i)) := by
    rw [hset]
    ext v
    rw [Finset.mem_filter, Finset.mem_erase, Multiset.mem_toFinset]
    constructor
    · intro hv
      rw [mem_roots hP0, IsRoot.def, eval_map_algebraMap] at hv
      have hmp : de16mp v = de16mp w := (minpoly.eq_of_irreducible_of_monic hirr hv hmon).symm
      have hv0 : v ≠ 0 := by
        intro h0
        rw [h0] at hmp
        unfold de16mp at hmp
        rw [minpoly.zero] at hmp
        exact hPX hmp.symm
      exact ⟨⟨hv0, Finset.mem_univ _⟩, hmp⟩
    · rintro ⟨⟨hv0, _⟩, hmp⟩
      rw [mem_roots hP0, IsRoot.def, eval_map_algebraMap, ← hmp]
      exact minpoly.aeval _ _
  rw [← Finset.sum_image (f := fun v : K => v) (de16_conj_inj w)]
  rw [← hset2]
  have hv : ((de16mp w).map (algebraMap (ZMod 2) K)).roots.toFinset.val = ((de16mp w).map (algebraMap (ZMod 2) K)).roots := (Multiset.toFinset_val _).trans (Multiset.dedup_eq_self.mpr hnodup)
  rw [Finset.sum, hv, Multiset.map_id']

theorem de16_reverse_reverse {P : (ZMod 2)[X]} (h : P.natTrailingDegree = 0) : P.reverse.reverse = P := by
  have hdeg : P.reverse.natDegree = P.natDegree := by rw [reverse_natDegree, h, Nat.sub_zero]
  ext n
  rw [coeff_reverse, hdeg, coeff_reverse]
  by_cases hn : n ≤ P.natDegree
  · rw [revAt_le hn, revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hn]
  · have hgt : P.natDegree < n := not_le.mp hn
    have hng : ¬ n ≤ P.reverse.natDegree := by rw [hdeg]; exact hn
    have e1 : (revAt P.natDegree) n = n := ite_eq_right hn
    rw [e1, e1]

theorem de16_mp_inv {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra (ZMod 2) K]
    (m : ℕ) (hcard : Fintype.card K = 2 ^ m) (w : K) (hw : w ≠ 0) :
    de16mp w⁻¹ = (de16mp w).reverse ∧ (de16mp w⁻¹).natDegree = (de16mp w).natDegree := by
  have hprops := de16_mp_props m hcard w hw
  obtain ⟨hirr, hmon, hPX, hc, hdm⟩ := (de16_mem_Irr m _).mp hprops.1
  set P := de16mp w with hPdef
  have htrail : P.natTrailingDegree = 0 := by
    rw [natTrailingDegree_eq_zero]; exact Or.inr (by rw [hc]; exact one_ne_zero)
  have hrevdeg : P.reverse.natDegree = P.natDegree := by
    rw [reverse_natDegree, htrail, Nat.sub_zero]
  have hrevmon : P.reverse.Monic := by
    rw [Monic.def, reverse_leadingCoeff, trailingCoeff, htrail, hc]
  have : Invertible w := invertibleOfNonzero hw
  have hae : aeval w⁻¹ P.reverse = 0 := by
    have hroot : aeval w P = 0 := hprops.2.1
    have hiff := eval₂_reverse_eq_zero_iff (algebraMap (ZMod 2) K) w P
    rw [invOf_eq_inv] at hiff
    rw [aeval_def, hiff, ← aeval_def]
    exact hroot
  have hdvd : de16mp w⁻¹ ∣ P.reverse := minpoly.dvd _ _ hae
  -- degrees equal via adjoin
  have hint : IsIntegral (ZMod 2) w := IsIntegral.of_finite _ _
  have hinti : IsIntegral (ZMod 2) w⁻¹ := IsIntegral.of_finite _ _
  have hadj : IntermediateField.adjoin (ZMod 2) {w⁻¹} = IntermediateField.adjoin (ZMod 2) {w} := by
    apply le_antisymm
    · apply IntermediateField.adjoin_simple_le_iff.mpr
      exact inv_mem (IntermediateField.mem_adjoin_simple_self (ZMod 2) w)
    · apply IntermediateField.adjoin_simple_le_iff.mpr
      have := inv_mem (IntermediateField.mem_adjoin_simple_self (ZMod 2) w⁻¹)
      rwa [inv_inv] at this
  have hdeg_eq : (de16mp w⁻¹).natDegree = P.natDegree := by
    show (minpoly (ZMod 2) w⁻¹).natDegree = (minpoly (ZMod 2) w).natDegree
    have e2 := IntermediateField.adjoin.finrank hinti
    have e3 := IntermediateField.adjoin.finrank hint
    rw [← e2, ← e3, hadj]
  have hmoninv : (de16mp w⁻¹).Monic := minpoly.monic hinti
  have heq : de16mp w⁻¹ = P.reverse := by
    symm
    apply eq_of_monic_of_dvd_of_natDegree_le hmoninv hrevmon hdvd
    rw [hrevdeg, hdeg_eq]
  exact ⟨heq, hdeg_eq⟩


theorem de16_sum_conj_inv {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra (ZMod 2) K]
    (m : ℕ) (hcard : Fintype.card K = 2 ^ m) (w : K) (hw : w ≠ 0) :
    ∑ i ∈ Finset.range (de16mp w).natDegree, (w⁻¹) ^ (2 ^ i) =
      algebraMap (ZMod 2) K ((de16mp w).coeff 1) := by
  have hinv := de16_mp_inv m hcard w hw
  have hs := de16_sum_conj m hcard w⁻¹ (inv_ne_zero hw)
  rw [hinv.2] at hs
  rw [hs, hinv.1]
  congr 1
  rw [coeff_reverse]
  have hprops := de16_mp_props m hcard w hw
  obtain ⟨hirr, hmon, hPX, hc, hdm⟩ := (de16_mem_Irr m _).mp hprops.1
  have htrail : (de16mp w).natTrailingDegree = 0 := by
    rw [natTrailingDegree_eq_zero]; exact Or.inr (by rw [hc]; exact one_ne_zero)
  have hrevdeg : (de16mp w).reverse.natDegree = (de16mp w).natDegree := by
    rw [reverse_natDegree, htrail, Nat.sub_zero]
  have hdpos : 1 ≤ (de16mp w).natDegree := hirr.natDegree_pos
  rw [revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hdpos]



theorem de16_frob_periodic {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra (ZMod 2) K]
    (z : K) (d : ℕ) (hz : z ^ (2 ^ d) = z) (k : ℕ) : z ^ (2 ^ k) = z ^ (2 ^ (k % d)) := by
  have hper : ∀ j, z ^ (2 ^ (j + d)) = z ^ (2 ^ j) := by
    intro j
    rw [show z ^ 2 ^ (j + d) = (z ^ 2 ^ d) ^ 2 ^ j by rw [show 2 ^ (j + d) = 2 ^ d * 2 ^ j by rw [pow_add, mul_comm], pow_mul], hz]
  have hmul : ∀ q j, z ^ (2 ^ (j + q * d)) = z ^ (2 ^ j) := by
    intro q
    induction q with
    | zero => intro j; simp
    | succ q ih =>
      intro j
      rw [Nat.succ_mul, ← Nat.add_assoc, hper, ih]
  conv_lhs => rw [← Nat.mod_add_div k d, mul_comm d (k / d)]
  exact hmul _ _

theorem de16_trace_group {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra (ZMod 2) K]
    (d q : ℕ) (z : K) (hz : z ^ (2 ^ d) = z) :
    ∑ i ∈ Finset.range (d * q), z ^ (2 ^ i) = q • (∑ i ∈ Finset.range d, z ^ (2 ^ i)) := by
  have hmod : ∀ k, z ^ (2 ^ k) = z ^ (2 ^ (k % d)) := de16_frob_periodic z d hz
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, succ_nsmul]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [hmod, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]

theorem de16_alg_nsmul {K : Type*} [Field K] [CharP K 2] [Algebra (ZMod 2) K] (n : ℕ) (c : ZMod 2) :
    n • algebraMap (ZMod 2) K c = algebraMap (ZMod 2) K ((n : ZMod 2) * c) := by
  rw [map_mul, map_natCast, nsmul_eq_mul]

theorem de16_psi_mp {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra (ZMod 2) K]
    (m : ℕ) (hodd : Odd m) (hcard : Fintype.card K = 2 ^ m) (w : K) (hw : w ≠ 0) :
    de16psi m (w + w⁻¹) = de16chi (de16mp w) ^ (m / (de16mp w).natDegree) := by
  have hprops := de16_mp_props m hcard w hw
  obtain ⟨hirr, hmon, hPX, hc, hdm⟩ := (de16_mem_Irr m _).mp hprops.1
  have hdvd := hprops.2.2
  set P := de16mp w with hPdef
  set d := P.natDegree with hddef
  have hd : 1 ≤ d := hirr.natDegree_pos
  have hwd : w ^ (2 ^ d) = w := de16_pow_two_pow_deg w
  have hzd : (w + w⁻¹) ^ (2 ^ d) = w + w⁻¹ := by
    rw [de16_add_pow_two, hwd, inv_pow, hwd]
  obtain ⟨q, hq⟩ := hdvd
  have hqd : m / d = q := by rw [hq, Nat.mul_div_cancel_left _ (by omega)]
  have hgrp : de16tr m (w + w⁻¹) = (m / d) • (∑ i ∈ Finset.range d, (w + w⁻¹) ^ (2 ^ i)) := by
    unfold de16tr
    rw [hq, de16_trace_group d q _ hzd, ← hq, hqd]
  have hsum : ∑ i ∈ Finset.range d, (w + w⁻¹) ^ (2 ^ i) =
      algebraMap (ZMod 2) K (P.coeff (d - 1) + P.coeff 1) := by
    simp_rw [de16_add_pow_two]
    rw [Finset.sum_add_distrib, map_add]
    rw [de16_sum_conj m hcard w hw, de16_sum_conj_inv m hcard w hw]
  have hqodd : Odd (m / d) := by
    rw [hqd]
    have : Odd (d * q) := by rw [← hq]; exact hodd
    exact (Nat.odd_mul.mp this).2
  have hqz : ((m / d : ℕ) : ZMod 2) = 1 := by
    obtain ⟨t, ht⟩ := hqodd
    rw [ht]
    push_cast
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add]
  rw [hsum] at hgrp
  rw [de16_alg_nsmul, hqz, one_mul] at hgrp
  have hchi : de16chi P = if P.coeff (d - 1) + P.coeff 1 = 0 then 1 else -1 := by
    unfold de16chi
    rw [ite_eq_right (show ¬ d = 0 by omega)]
  have hpow : de16chi P ^ (m / d) = de16chi P := by
    rw [hchi]
    split_ifs
    · exact one_pow _
    · exact hqodd.neg_one_pow
  rw [hpow, hchi]
  by_cases h0 : P.coeff (d - 1) + P.coeff 1 = 0
  · rw [ite_eq_left h0]
    rw [h0, map_zero] at hgrp
    exact de16psi_eq_one m _ hgrp
  · have h1 : P.coeff (d - 1) + P.coeff 1 = 1 := (de16_zmod2 _).resolve_left h0
    rw [ite_eq_right h0]
    rw [h1, map_one] at hgrp
    exact de16psi_eq_neg m _ (by rw [hgrp]; exact one_ne_zero)

theorem de16_K_eq_T {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra (ZMod 2) K]
    (m : ℕ) (hm : 1 ≤ m) (hodd : Odd m) (hcard : Fintype.card K = 2 ^ m) :
    ∑ w ∈ Finset.univ.erase (0 : K), de16psi m (w + w⁻¹) = PowerSeries.coeff m (de16T m) := by
  rw [de16_coeff_T m hm]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun w => de16mp w) (t := de16Irr m)
    (fun w hw => (de16_mp_props m hcard w (Finset.ne_of_mem_erase hw)).1)]
  apply Finset.sum_congr rfl
  intro P hP
  by_cases hdvd : P.natDegree ∣ m
  · rw [ite_eq_left hdvd]
    have hconst : ∀ w ∈ (Finset.univ.erase (0 : K)).filter (fun w => de16mp w = P),
        de16psi m (w + w⁻¹) = de16chi P ^ (m / P.natDegree) := by
      intro w hw
      rw [Finset.mem_filter, Finset.mem_erase] at hw
      rw [de16_psi_mp m hodd hcard w hw.1.1, hw.2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, (de16_roots_mp m hcard P hP hdvd).1, nsmul_eq_mul]
  · rw [ite_eq_right hdvd]
    apply Finset.sum_eq_zero
    intro w hw
    rw [Finset.mem_filter, Finset.mem_erase] at hw
    exfalso
    have := (de16_mp_props m hcard w hw.1.1).2.2
    rw [hw.2] at this
    exact hdvd this

theorem wishpool_solution : wishpool_target_prop := by
  intro m hm hodd K _ _ _ hcard
  let := ZMod.algebra (R := K) 2
  have hm1 : 1 ≤ m := by omega
  have h1 := de16_step1 (K := K) m hm1 hcard
  have h2 := de16_K_eq_T (K := K) m hm1 hodd hcard
  have h3 := de16_ST m hm1
  have hS : PowerSeries.coeff m de16S = -de16frob m := by
    unfold de16S
    rw [PowerSeries.coeff_mk, ite_eq_right (by omega)]
  show 4 * (Nat.card { w : K // w ≠ 0 ∧ de16tr m w = 0 ∧ de16tr m (w⁻¹) = 0 } : ℤ) =
      (2 : ℤ) ^ m - 3 - de16frob m
  rw [h1, h2, ← h3, hS]
  ring
