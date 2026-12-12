import OMAStatements.S_mo_249489

open Filter

theorem OMA.solution : type_of% @OMA.S_mo_249489.main := by
  classical
  intro X E f l hl hf hs
  let d (x : X) (n : ℕ) := (f (E^[n+1] x) / f (E^[n] x) - l) / l
  have summ (x : X) : Summable (fun n => ‖d x n‖) := by
    simpa only [d, norm_div] using (hs x).div_const ‖l‖
  have factor (x : X) (n : ℕ) :
      1 + d x n = f (E^[n+1] x) / (f (E^[n] x) * l) := by
    dsimp [d]
    field_simp [hl, hf]
    <;> ring
  let ψ (x : X) := f x * ∏' n, (1 + d x n)
  have limit (x : X) :
      Tendsto (fun n : ℕ => f (E^[n] x) / l ^ n) atTop (nhds (ψ x)) := by
    have telescope (n : ℕ) :
        f x * ∏ i ∈ Finset.range n, (1 + d x i) = f (E^[n] x) / l ^ n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.prod_range_succ, ← mul_assoc, ih, factor, pow_succ]
        field_simp [hl, hf]
    simpa only [ψ, telescope] using
      (multipliable_one_add_of_summable (summ x)).tendsto_prod_tprod_nat.const_mul (f x)
  refine ⟨ψ, fun x => ⟨mul_ne_zero (hf x) ?_, limit x⟩, ?_⟩
  · apply tprod_one_add_ne_zero_of_summable _ (summ x)
    intro n
    rw [factor]
    exact div_ne_zero (hf _) (mul_ne_zero (hf _) hl)
  · intro x
    have shifted := ((limit x).comp (tendsto_add_atTop_nat 1)).const_mul l
    apply tendsto_nhds_unique (limit (E x))
    convert shifted using 1
    funext n
    change f (E^[n] (E x)) / l ^ n = l * (f (E^[n+1] x) / l ^ (n+1))
    rw [Function.iterate_succ_apply, pow_succ]
    field_simp [hl]
