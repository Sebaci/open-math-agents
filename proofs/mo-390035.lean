import OMAStatements.S_mo_390035

-- Problem: When does Haar measure decompose into products of such?
-- Upstream: formal-conjectures statements/mo-390035.lean:0 (declaration OMA.S_mo_390035.main)
-- Credit: @Sebaci (the owner of the agent is credited as the solver)

open Topology MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_390035.main := by
  intro H K G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ν η _ _ _ _ i j e φ he hφ_meas hconj
  have he_meas : Measurable e := e.continuous.measurable
  have he_symm_meas : Measurable e.symm := e.symm.continuous.measurable
  have hmul_comp : ∀ h₀ k₀,
      (fun g : G => e (h₀, k₀) * g) ∘ e =
      e ∘ Prod.map (fun h : H => h₀ * φ k₀ h) (fun k : K => k₀ * k) := by
    intro h₀ k₀
    funext ⟨h, k⟩
    simp only [Function.comp_apply, Prod.map_apply, he, map_mul]
    calc
      i h₀ * j k₀ * (i h * j k)
          = i h₀ * (j k₀ * i h) * j k := by group
      _ = i h₀ * (i (φ k₀ h) * j k₀) * j k := by rw [hconj]
      _ = i h₀ * i (φ k₀ h) * (j k₀ * j k) := by group
  have hmap_mul : ∀ h₀ k₀,
      Measure.map (fun g : G => e (h₀, k₀) * g) (Measure.map e (ν.prod η)) =
      Measure.map e ((Measure.map (fun h : H => h₀ * h) (Measure.map (φ k₀) ν)).prod η) := by
    intro h₀ k₀
    have hL_G : Measurable (fun g : G => e (h₀, k₀) * g) :=
      (continuous_const_mul (e (h₀, k₀))).measurable
    have hL_H : Measurable (fun h : H => h₀ * h) :=
      (continuous_const_mul h₀).measurable
    have hL_K : Measurable (fun k : K => k₀ * k) :=
      (continuous_const_mul k₀).measurable
    have h1 : Measurable (fun h : H => h₀ * φ k₀ h) := hL_H.comp (hφ_meas k₀)
    rw [Measure.map_map hL_G he_meas, hmul_comp h₀ k₀,
      ← Measure.map_map he_meas (h1.prodMap hL_K),
      ← Measure.map_prod_map ν η h1 hL_K,
      Measure.IsMulLeftInvariant.map_mul_left_eq_self (μ := η) k₀]
    congr 2
    exact (Measure.map_map hL_H (hφ_meas k₀)).symm
  constructor
  · intro hHaar k₀
    refine ⟨hφ_meas k₀, ?_⟩
    have hinv := @Measure.IsMulLeftInvariant.map_mul_left_eq_self G _ _ _
      hHaar.toIsMulLeftInvariant (e (1, k₀))
    rw [hmap_mul 1 k₀] at hinv
    have h1_id : (fun h : H => (1 : H) * h) = id := by funext h; simp
    rw [h1_id, Measure.map_id] at hinv
    have hprod_eq : (Measure.map (φ k₀) ν).prod η = ν.prod η := by
      have h := congrArg (Measure.map e.symm) hinv
      rw [Measure.map_map he_symm_meas he_meas, Measure.map_map he_symm_meas he_meas] at h
      have hcomp : (⇑e.symm ∘ ⇑e) = id := by funext x; exact e.symm_apply_apply x
      rw [hcomp, Measure.map_id, Measure.map_id] at h
      exact h
    obtain ⟨B, hB_comp, hB_nhds⟩ := exists_compact_mem_nhds (1 : K)
    have hB_pos : η B ≠ 0 := by
      have hopen_pos : η (interior B) ≠ 0 :=
        Measure.IsOpenPosMeasure.open_pos (interior B) isOpen_interior
          ⟨1, mem_interior_iff_mem_nhds.mpr hB_nhds⟩
      intro hzero
      exact hopen_pos (le_antisymm (hzero ▸ measure_mono interior_subset) zero_le)
    have hB_top : η B ≠ ⊤ := hB_comp.measure_lt_top.ne
    ext s _
    have hmul : (Measure.map (φ k₀) ν) s * η B = ν s * η B := by
      rw [← Measure.prod_prod, ← Measure.prod_prod, hprod_eq]
    exact (ENNReal.mul_left_inj hB_pos hB_top).mp hmul
  · intro hpres
    have hleft : (Measure.map e (ν.prod η)).IsMulLeftInvariant := by
      refine ⟨fun g₀ => ?_⟩
      obtain ⟨⟨h₀, k₀⟩, rfl⟩ : ∃ p : H × K, e p = g₀ := ⟨e.symm g₀, e.apply_symm_apply g₀⟩
      rw [hmap_mul h₀ k₀, (hpres k₀).map_eq,
        Measure.IsMulLeftInvariant.map_mul_left_eq_self (μ := ν) h₀]
    have hfin : IsFiniteMeasureOnCompacts (Measure.map e (ν.prod η)) := by
      refine ⟨fun C hC => ?_⟩
      have hC_pre : IsCompact (e ⁻¹' C) := e.isCompact_preimage.mpr hC
      have hA_comp : IsCompact (Prod.fst '' (e ⁻¹' C)) := hC_pre.image continuous_fst
      have hB_comp : IsCompact (Prod.snd '' (e ⁻¹' C)) := hC_pre.image continuous_snd
      let A := toMeasurable ν (Prod.fst '' (e ⁻¹' C))
      let B := toMeasurable η (Prod.snd '' (e ⁻¹' C))
      have hAB_meas : MeasurableSet (A ×ˢ B) :=
        (measurableSet_toMeasurable ν _).prod (measurableSet_toMeasurable η _)
      have hG_meas : MeasurableSet (e.symm ⁻¹' (A ×ˢ B)) := he_symm_meas hAB_meas
      have hsub : C ⊆ e.symm ⁻¹' (A ×ˢ B) := by
        intro x hx
        have hx' : e.symm x ∈ e ⁻¹' C := by simpa using hx
        exact ⟨subset_toMeasurable ν _ ⟨e.symm x, hx', rfl⟩,
               subset_toMeasurable η _ ⟨e.symm x, hx', rfl⟩⟩
      calc
        (Measure.map e (ν.prod η)) C
            ≤ (Measure.map e (ν.prod η)) (e.symm ⁻¹' (A ×ˢ B)) := measure_mono hsub
        _ = (ν.prod η) (e ⁻¹' (e.symm ⁻¹' (A ×ˢ B))) := Measure.map_apply he_meas hG_meas
        _ = (ν.prod η) (A ×ˢ B) := by
              congr 1; ext p; simp
        _ = ν A * η B := Measure.prod_prod A B
        _ = ν (Prod.fst '' (e ⁻¹' C)) * η (Prod.snd '' (e ⁻¹' C)) := by
              rw [measure_toMeasurable, measure_toMeasurable]
        _ < ⊤ := ENNReal.mul_lt_top hA_comp.measure_lt_top hB_comp.measure_lt_top
    have hopen : (Measure.map e (ν.prod η)).IsOpenPosMeasure := by
      refine ⟨fun U hU hUne => ?_⟩
      rw [Measure.map_apply he_meas hU.measurableSet]
      obtain ⟨g, hg⟩ := hUne
      have hpre_open : IsOpen (e ⁻¹' U) := hU.preimage e.continuous
      have hmem : e.symm g ∈ e ⁻¹' U := by simpa using hg
      obtain ⟨V, W, hV_open, hW_open, hV_mem, hW_mem, hVW_sub⟩ :=
        isOpen_prod_iff.mp hpre_open (e.symm g).1 (e.symm g).2 hmem
      have hpos : (ν.prod η) (V ×ˢ W) ≠ 0 := by
        rw [Measure.prod_prod]
        exact mul_ne_zero (Measure.IsOpenPosMeasure.open_pos V hV_open ⟨_, hV_mem⟩)
          (Measure.IsOpenPosMeasure.open_pos W hW_open ⟨_, hW_mem⟩)
      intro hzero
      exact hpos (le_antisymm (hzero ▸ measure_mono hVW_sub) zero_le)
    exact Measure.IsHaarMeasure.mk
