import Orient.Vib.Mod.Paths
import Orient.Vib.Pin
import Orient.Swap.Str.White

noncomputable section
open LJ LJ.Local Finset
open scoped Classical
namespace Orient.Swap.Str
open Concrete

def idealMetric (R : ℕ) {M : ℕ} (u : Field M) :=
  ‖Vib.mean (pinSet R M) u‖^2 + 24*Vib.Mod.edges u

private lemma zero_edges_constant {M : ℕ} (u : Field M) (he : Vib.Mod.edges u = 0)
    (i j : Vib.Sites M) : u j = u i := by
  have hm : 0 < M := (Nat.zero_le _).trans_lt i.1.isLt
  obtain ⟨v,hv⟩ := Vib.FinVol.transitive hm i j
  have mem : v ∈ Concrete.box (rad v) := by
    simp only [Concrete.box,mem_product,mem_Icc,rad]
    omega
  have nn (k : Vib.Sites M) : 0 ≤ Vib.Mod.localEdges (rad v) (periodic u k) :=
    sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have cost := (single_le_sum (fun k _ => nn k) (mem_univ i)).trans (Vib.Mod.local_sum u (rad v))
  rw [he,mul_zero,mul_zero] at cost
  have bound := Vib.Mod.box_sq (periodic u i) mem (w := 0) (by simp [Concrete.box])
  rw [Vib.at_zero,Vib.FinVol.reindex hm,hv] at bound
  have zero := bound.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) cost)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm zero (sq_nonneg _))))

private lemma idealMetric_zero {R M : ℕ} (hp : (pinSet R M).Nonempty) {u : Field M}
    (h : idealMetric R u = 0) : u = 0 := by
  unfold idealMetric at h
  have he : Vib.Mod.edges u = 0 := le_antisymm
    (by linarith only [h,sq_nonneg ‖Vib.mean (pinSet R M) u‖]) (Vib.Mod.edges_nn u)
  rw [he,mul_zero,add_zero,sq_eq_zero_iff,norm_eq_zero] at h
  funext i
  have eq : Vib.shift (0 : Field M) (u i) = u := by
    funext j
    simp only [Vib.shift,Pi.zero_apply,zero_add]
    exact (zero_edges_constant u he i j).symm
  have pin := Vib.mean_shift hp (0 : Field M) (u i)
  rw [eq,h,map_zero,zero_add] at pin
  exact pin.symm

private def idealDir : Fin 3 → Lattice := ![Vib.e,Vib.R Vib.e,Vib.R (Vib.R Vib.e)]

private abbrev IdealGraph (M : ℕ) := PiLp 2 (fun _ : Option (Fin 3 × Vib.Sites M) => Plane)

private def idealEmbed (R : ℕ) {M : ℕ} (hm : 0 < M) : Field M →ₗ[ℝ] IdealGraph M :=
  let site := LinearMap.proj (R := ℝ) (φ := fun _ : Vib.Sites M => Plane)
  let row : Option (Fin 3 × Vib.Sites M) → Field M →ₗ[ℝ] Plane
    | none => Vib.mean (pinSet R M)
    | some (k,i) => Real.sqrt 24 • (site (Vib.FinVol.translation hm (idealDir k) i) - site i)
  (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp (LinearMap.pi row)

private lemma idealEmbed_norm (R : ℕ) {M : ℕ} (hm : 0 < M) (u : Field M) :
    ‖idealEmbed R hm u‖^2 = idealMetric R u := by
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_option,Fintype.sum_prod_type]
  change ‖Vib.mean (pinSet R M) u‖^2 + (∑ k : Fin 3, ∑ i : Vib.Sites M,
    ‖Real.sqrt 24 • (u (Vib.FinVol.translation hm (idealDir k) i)-u i)‖^2) = _
  simp only [← Vib.FinVol.reindex hm,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 24),← Finset.mul_sum,Fin.sum_univ_three]
  rfl

theorem metric_coords {R M : ℕ} (hp : (pinSet R M).Nonempty) :
    ∃ (d : ℕ) (F : Field M ≃L[ℝ] Vec d), ∀ u, ‖F u‖^2 = idealMetric R u := by
  have hm : 0 < M := (Nat.zero_le _).trans_lt hp.choose.1.isLt
  have inj : Function.Injective (idealEmbed R hm) := by
    intro u v eq
    apply sub_eq_zero.mp
    apply idealMetric_zero hp
    rw [← idealEmbed_norm R hm,map_sub,eq,sub_self,norm_zero,zero_pow (by decide)]
  let e := LinearEquiv.ofInjective (idealEmbed R hm) inj
  let b := stdOrthonormalBasis ℝ (LinearMap.range (idealEmbed R hm))
  refine ⟨_,(e.trans b.repr.toLinearEquiv).toContinuousLinearEquiv,fun u => ?_⟩
  change ‖b.repr (e u)‖^2 = _
  rw [LinearIsometryEquiv.norm_map]
  exact idealEmbed_norm R hm u

end Orient.Swap.Str
