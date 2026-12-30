import Order.GuardJet
import Order.OffsetResponse

noncomputable section
open LJ hiding phi
open Real Filter Topology Finset
open scoped Classical
namespace Orient.Vib.Mod
open Concrete

lemma relax_speed {D d e P : ℝ} (h : ∀ R > D, |d| ≤ P*R ∧ |e| ≤ P*R^2) :
    |d| ≤ P*D ∧ |e| ≤ P*D^2 := by
  constructor
  · refine ge_of_tendsto (f := fun x => P*x) (continuous_const.mul continuous_id
      |>.continuousWithinAt (x := D) (s := Set.Ioi D)) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr using (h r hr).1
  refine ge_of_tendsto (f := fun x => P*x^2)
    ((show Continuous (fun x : ℝ => P*x^2) by fun_prop).continuousWithinAt
      (x := D) (s := Set.Ioi D)) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr using (h r hr).2

def listDrift (a : Params) (U : Correction) (V : Finset Lattice) (k : ℕ) (z q u v : Patch) :=
  deriv (fun t : ℝ => listDifference a U V k (z+t • u) (q+t • v)) 0

theorem difference_line {η τ B : ℝ} (he : 0 < η) (ht : 0 < τ) (hb : 0 ≤ B) :
    ∃ A ≥ (1:ℝ), ∀ {a : Params} {l L δ : ℝ} {U : Correction},
      Margin a l → a.η = η → a.pairTol = τ → 1 ≤ a.β →
      Regular a.η L U → PlaneNorm a.η U δ → 0 ≤ δ →
      ∀ (k : ℕ) (z q u v : Patch) (D : ℝ), let V := offsets (B*2^k)
      z 0 = 0 → q 0 = 0 → u 0 = 0 → v 0 = 0 → Apart l z (insert 0 V) →
      0 ≤ D → (∀ i ∈ insert 0 V, ‖u i‖ ≤ D) → (∀ i ∈ insert 0 V, ‖v i‖ ≤ D) →
      let P := A*δ*(4/63:ℝ)^k
      ∃ e, Line (fun t : ℝ => listDifference a U V k (z+t • u) (q+t • v))
          (listDrift a U V k z q u v) e ∧
        |listDifference a U V k z q| ≤ P ∧ |listDrift a U V k z q u v| ≤ P*D ∧ |e| ≤ P*D^2 := by
  obtain ⟨K,hk,cut⟩ := guarded_line he ht hb
  obtain ⟨C,hc,raw⟩ := phi_line he hb
  refine ⟨C+K,by linarith,?_⟩
  intro a l L δ U m eta tol hβ reg norm hd k z q u v D V hz hq hu hv sep dp du dv P
  subst η τ
  let F (t : ℝ) := listDifference a U V k (z+t • u) (q+t • v)
  have gap : a.η < l := by linarith only [m.eta,m.gap]
  have apart : Apart a.η z (insert 0 V) := fun i hi j hj ne => gap.trans (sep i hi j hj ne)
  have main (R) (hr : D < R) :
      Line F (deriv F 0) (deriv (deriv F) 0) ∧ |listDifference a U V k z q| ≤ P ∧
      |deriv F 0| ≤ P*R ∧ |deriv (deriv F) 0| ≤ P*R^2 := by
    have rp := dp.trans_lt hr
    obtain ⟨d,e,g,val,b₁,b₂⟩ := cut m rfl rfl hβ reg norm hd k z q u v R hz hq hu hv
      sep rp (fun i hi => (du i hi).trans hr.le) (fun i hi => (dv i hi).trans hr.le)
    obtain ⟨x,y,f,w,a₁,a₂⟩ := raw reg norm hd k z u R hz hu apart rp.le
      (fun i hi => (du i (mem_insert_of_mem hi)).trans hr.le)
    have jet : Line F (x-d) (y-e) := f.sub g
    rw [jet.second.deriv,jet.first.deriv]
    have base : C*δ*(1/16:ℝ)^k ≤ C*δ*(4/63:ℝ)^k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) k)
        (mul_nonneg (zero_le_one.trans hc) hd)
    unfold P
    refine ⟨jet,?_,?_,?_⟩
    · exact (abs_sub _ _).trans ((add_le_add (w.trans base) val).trans_eq (by ring))
    · exact (abs_sub _ _).trans ((add_le_add (a₁.trans
        (mul_le_mul_of_nonneg_right base rp.le)) b₁).trans_eq (by ring))
    exact (abs_sub _ _).trans ((add_le_add (a₂.trans
      (mul_le_mul_of_nonneg_right base (sq_nonneg _))) b₂).trans_eq (by ring))
  obtain ⟨jet,val,_⟩ := main (D+1) (by linarith)
  exact ⟨_,jet,val,relax_speed (fun _ hr => (main _ hr).2.2)⟩

end Orient.Vib.Mod
