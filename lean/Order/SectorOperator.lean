import Order.SectorSpace

noncomputable section
open LJ Set Filter Topology
open scoped Classical
namespace Orient.Evo

def boundedAction (r : Run) (j : ℕ) (p : Period) (B : ℝ → (Cloud → ℝ) → Cloud → ℝ) :=
  (∀ t ∈ Icc (0:ℝ) 1, ∀ f g M N, sectorBound r j p f M → sectorBound r j p g N →
    ∀ c : ℝ, B t (c • f + g) = c • B t f + B t g) ∧
  (∀ t ∈ Icc (0:ℝ) 1, ∀ w M, sectorBound r j p w M → (∀ X, 0 ≤ w X) → ∀ X,
      B t w X = action r j p t (if r.sectorOK j p X then X else ∅) w) ∧
  ∃ K : ℝ, 0 < K ∧ ∀ w M, sectorBound r j p w M → ∀ t ∈ Icc (0:ℝ) 1,
    sectorBound r j p (B t w) (K*M) ∧ ∀ s ∈ Icc (0:ℝ) 1,
      sectorBound r j p (B t w-B s w) (K*|t-s| * M)

namespace SectorOperator
variable {r : Run} {j : ℕ} {p : Period} {B : ℝ → (Cloud → ℝ) → Cloud → ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma enlarge {w : Cloud → ℝ} {M N : ℝ} (h : sectorBound r j p w M) (le : M ≤ N) :
    sectorBound r j p w N := by
  refine ⟨fun X => (h.1 X).trans le,fun k x σ sep col => ?_⟩
  obtain ⟨smooth,bound⟩ := h.2 k x σ sep col
  exact ⟨smooth,fun n hn => (bound n hn).trans le⟩

private lemma constant_one (r : Run) (j : ℕ) (p : Period) : sectorBound r j p 1 1 := by
  refine ⟨fun _ => by simp,fun k x σ _ _ => ?_⟩
  have eq : readSector p σ 1 = fun _ => 1 := rfl
  rw [eq]
  refine ⟨contDiffAt_const,fun n _ => ?_⟩
  by_cases hn : n = 0
  · subst n
    simp
  rw [iteratedFDeriv_const_of_ne hn,Pi.zero_apply,norm_zero]
  exact zero_le_one

-- The range condition gives a preimage for every bounded output. Injectivity
-- also identifies the preimage of a difference, with the same norm bound.
private lemma lift_action (h : boundedAction r j p B) (e : E →ₗ[ℝ] (Cloud → ℝ))
    (inj : Function.Injective e) (bound : ∀ u, sectorBound r j p (e u) ‖u‖)
    (realize : ∀ w M, sectorBound r j p w M → ∃ u, e u = w ∧ ‖u‖ ≤ M) :
    ∃ T : ℝ → E →L[ℝ] E, ContinuousOn T (Icc 0 1) ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∀ u, e (T t u) = B t (e u) := by
  obtain ⟨K,hK,estimate⟩ := h.2.2
  have op (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ∃ L : E →L[ℝ] E, ∀ u, e (L u) = B t (e u) := by
    have pre (u : E) : ∃ v, e v = B t (e u) ∧ ‖v‖ ≤ K*‖u‖ :=
      realize _ _ (estimate _ _ (bound u) t ht).1
    choose f hf using pre
    have add (u v : E) : f (u+v) = f u + f v := by
      apply inj
      rw [(hf _).1,map_add,map_add,(hf _).1,(hf _).1]
      simpa only [one_smul] using h.1 t ht _ _ _ _ (bound u) (bound v) 1
    have zero : f 0 = 0 := add_left_cancel ((add 0 0).symm.trans (by rw [zero_add,add_zero]))
    have smul (c : ℝ) (u : E) : f (c • u) = c • f u := by
      apply inj
      rw [(hf _).1,map_smul,map_smul,(hf _).1]
      have hz : B t (e 0) = 0 := (hf 0).1.symm.trans (by rw [zero,map_zero])
      have lin := h.1 t ht _ _ _ _ (bound u) (bound 0) c
      rw [hz,map_zero,add_zero,add_zero] at lin
      exact lin
    let L : E →ₗ[ℝ] E := ⟨⟨f,add⟩,smul⟩
    exact ⟨L.mkContinuous K (fun u => (hf u).2),fun u => (hf u).1⟩
  let T := fun t => if ht : t ∈ Icc (0:ℝ) 1 then (op t ht).choose else 0
  have act (t) (ht : t ∈ Icc (0:ℝ) 1) (u : E) : e (T t u) = B t (e u) := by
    rw [show T t = _ from dite_eq_left ht]
    exact (op t ht).choose_spec u
  refine ⟨T,?_,act⟩
  suffices LipschitzOnWith ⟨K,hK.le⟩ T (Icc (0:ℝ) 1) from this.continuousOn
  apply LipschitzOnWith.of_dist_le_mul
  intro t ht s hs
  rw [dist_eq_norm,Real.dist_eq]
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK.le (abs_nonneg _))
  intro u
  obtain ⟨v,hv,le⟩ := realize _ _ ((estimate _ _ (bound u) t ht).2 s hs)
  have eq : (T t-T s) u = v := by
    apply inj
    change e (T t u - T s u) = e v
    rw [map_sub,act t ht,act s hs,hv]
  rw [eq]
  exact le

private lemma build (h : boundedAction r j p B) (e : E →ₗ[ℝ] (Cloud → ℝ))
    (inj : Function.Injective e) (bound : ∀ u, sectorBound r j p (e u) ‖u‖)
    (realize : ∀ w M, sectorBound r j p w M → ∃ u, e u = w ∧ ‖u‖ ≤ M) :
    ∃ T : Representation r j p E, (∀ X u, T.eval X u = e u X) ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∀ u, e (T.B t u) = B t (e u) := by
  obtain ⟨one,unit,_⟩ := realize _ _ (constant_one r j p)
  obtain ⟨L,cont,act⟩ := lift_action h e inj bound realize
  let ev := fun X : Cloud => (LinearMap.proj X).comp e
  have le (X : Cloud) (u : E) : ‖ev X u‖ ≤ 1*‖u‖ := by
    rw [one_mul,Real.norm_eq_abs]
    exact (bound u).1 X
  let eval := fun X => (ev X).mkContinuous 1 (le X)
  have apply (t) (ht : t ∈ Icc (0:ℝ) 1) (u : E) (pos : ∀ X, 0 ≤ eval X u) (X : Cloud) :
      eval X (L t u) = action r j p t (if r.sectorOK j p X then X else ∅) (fun Y => eval Y u) :=
    (congrFun (act t ht u) X).trans (h.2.1 t ht _ _ (bound u) pos X)
  refine ⟨⟨eval,one,fun X => congrFun unit X,
    ⟨1,fun X _ => (eval X).opNorm_le_bound zero_le_one (le X)⟩,
    fun u k x σ sep col => ((bound u).2 k x σ sep col).1,L,cont,apply⟩,fun _ _ => rfl,act⟩

end SectorOperator

theorem represented {r : Run} {j : ℕ} {p : Period}
    {B : ℝ → (Cloud → ℝ) → Cloud → ℝ} (h : boundedAction r j p B) :
    Acts r j p ∧
    ∃ w : ℝ → Cloud → ℝ, w 0 = 1 ∧ (∀ t ∈ Icc (0:ℝ) 1, ∀ X, 1 ≤ w t X) ∧
      (∃ M : ℝ, ∀ t ∈ Icc (0:ℝ) 1, sectorBound r j p (w t) M) ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝[Icc (0:ℝ) 1] t,
        sectorBound r j p (w s - w t - (s-t) • B t (w t)) (ε*|s-t|) := by
  obtain ⟨E,_,_,_,e,inj,bound,realize⟩ := sector_space r j p
  obtain ⟨T,eval,act⟩ := SectorOperator.build h e inj bound realize
  have pos (t) (ht : t ∈ Icc (0:ℝ) 1) (u : E) (hu : ∀ X, 0 ≤ T.eval X u) (X) :
      0 ≤ T.eval X (T.B t u) := by
    rw [T.apply t ht u hu X]
    exact div_nonneg (MeasureTheory.integral_nonneg fun _ => ENNReal.toReal_nonneg) (sq_nonneg _)
  obtain ⟨u,h₀,cont,sol⟩ := positive_evolution T.eval T.unit T.continuous pos
  refine ⟨⟨E,inferInstance,inferInstance,inferInstance,⟨T⟩⟩,fun t => e (u t),?_,?_,?_,?_⟩
  · change e (u 0) = 1
    rw [h₀]
    exact funext fun X => (eval X _).symm.trans (T.unit X)
  · intro t ht X
    exact ((sol t ht).1 X).trans_eq (eval X _)
  · obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn cont
    exact ⟨M,fun t ht => SectorOperator.enlarge (bound _) (hM t ht)⟩
  intro t ht ε hε
  filter_upwards [(sol t ht).2.isLittleO.bound hε] with s hs
  have rem := SectorOperator.enlarge (bound (u s - u t - (s-t) • T.B t (u t))) hs
  rw [map_sub,map_sub,map_smul,act t ht,Real.norm_eq_abs] at rem
  exact rem

end Orient.Evo
