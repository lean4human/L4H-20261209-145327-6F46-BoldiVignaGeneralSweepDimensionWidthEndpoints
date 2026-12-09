-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Combinatorics.SweepDimension.Endpoints

open D5.S3.Combinatorics.SweepDimension

private theorem boldiVigna_hasSweep_iff (α : Type) [PartialOrder α] (k : ℕ) :
    BoldiVignaSweep.HasSweep α k ↔
      ∃ orders : Fin k → Basic.LinearOrderRel (α := α),
        Basic.IsSweepSystem k orders := by
  constructor
  · rintro ⟨orders, hlinear, hsep⟩
    exact ⟨fun i => ⟨orders i, hlinear i⟩, hsep⟩
  · rintro ⟨orders, hsep⟩
    exact ⟨fun i => (orders i).rel, fun i => (orders i).isLinear, hsep⟩

private theorem boldiVigna_dimension_eq (α : Type) [Fintype α] [DecidableEq α]
    [PartialOrder α] :
    BoldiVignaSweep.sweepDimension α = Upper.sweepDimension (α := α) := by
  classical
  have hUpstream : ∃ k, ∃ orders : Fin k → Basic.LinearOrderRel (α := α),
      Basic.IsSweepSystem k orders :=
    ⟨Basic.theta (α := α), Upper.exists_sweep_theta⟩
  have hTarget : ∃ k, BoldiVignaSweep.HasSweep α k := by
    obtain ⟨k, hk⟩ := hUpstream
    exact ⟨k, (boldiVigna_hasSweep_iff α k).mpr hk⟩
  unfold BoldiVignaSweep.sweepDimension
  rw [dif_pos hTarget]
  change Nat.find hTarget = Nat.find hUpstream
  exact le_antisymm
    (Nat.find_min' hTarget ((boldiVigna_hasSweep_iff α _).mpr (Nat.find_spec hUpstream)))
    (Nat.find_min' hUpstream ((boldiVigna_hasSweep_iff α _).mp (Nat.find_spec hTarget)))

private theorem boldiVigna_theta_eq (α : Type) [Fintype α] [DecidableEq α]
    [PartialOrder α] : BoldiVignaSweep.theta α = Basic.theta (α := α) := rfl

private theorem boldiVigna_width_eq (α : Type) [Fintype α] [PartialOrder α] :
    BoldiVignaSweep.width α = FiniteDilworth.maxAntichainSize α := rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro α _ _ _ hn
  simpa only [boldiVigna_dimension_eq, boldiVigna_theta_eq, boldiVigna_width_eq] using
    (Endpoints.result (α := α) hn)
