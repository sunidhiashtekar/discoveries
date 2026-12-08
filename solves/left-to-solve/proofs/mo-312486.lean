import OMAStatements.S_mo_312486

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_312486.main := by
  intro k A _ _ _
  let S := k ∙ (1 : A)
  let μ := LinearMap.mul' k A
  let q := S.mkQ.lTensor A
  let f := q.comp (LinearMap.ker μ).subtype
  have hunit : S.mkQ 1 = 0 := Submodule.Quotient.mk_eq_zero _ |>.mpr
    (Submodule.mem_span_singleton_self (1 : A))
  have hinj : Function.Injective f := by
    intro u v huv
    have hker : u.val - v.val ∈ LinearMap.ker q := by
      change q (u.val - v.val) = 0
      exact (map_sub q _ _).trans (sub_eq_zero.mpr huv)
    change u.val - v.val ∈ LinearMap.ker (S.mkQ.lTensor A) at hker
    rw [lTensor_mkQ] at hker
    obtain ⟨w, hw⟩ := hker
    have recover (w : A ⊗[k] S) :
        S.subtype.lTensor A w = (μ (S.subtype.lTensor A w)) ⊗ₜ[k] (1 : A) := by
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul x y =>
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp y.property
        change x ⊗ₜ[k] (y : A) = (x * (y : A)) ⊗ₜ[k] (1 : A)
        rw [← hc, TensorProduct.tmul_smul, mul_smul_comm, mul_one, TensorProduct.smul_tmul']
      | add u v hu hv =>
        simp only [map_add, TensorProduct.add_tmul, ← hu, ← hv]
    have hh := recover w
    rw [hw, map_sub, (show μ u.val = 0 from u.property),
      (show μ v.val = 0 from v.property), sub_self, TensorProduct.zero_tmul] at hh
    exact Subtype.ext (sub_eq_zero.mp hh)
  have hsurj : Function.Surjective f := by
    intro z
    obtain ⟨t, ht⟩ := LinearMap.lTensor_surjective A S.mkQ_surjective z
    let w := t - μ t ⊗ₜ[k] (1 : A)
    have hw : μ w = 0 := by simp [w, μ]
    refine ⟨⟨w, hw⟩, ?_⟩
    change q (t - μ t ⊗ₜ[k] (1 : A)) = z
    rw [map_sub]
    change q t - μ t ⊗ₜ[k] S.mkQ 1 = z
    simpa [hunit] using ht
  exact ⟨LinearEquiv.ofBijective f ⟨hinj, hsurj⟩, fun _ => rfl⟩
