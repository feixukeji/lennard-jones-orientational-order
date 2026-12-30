import Order.LocalHJetsKernel

noncomputable section
open LJ Set Filter MeasureTheory Topology
open scoped Classical Convolution
namespace Orient.Swap.Jet.LocalBound
open Concrete

variable {ι : Type} [Fintype ι] {r c M K D : ℝ} {k : ℕ}
  {F : (ι → Plane) → ℝ} {x : Map → ι → Plane}

def Moves (c : ℝ) (x : Map → ι → Plane) :=
  ∀ o : Dir, (∀ u t, x (line u o t) = x u) ∨
    ∃ i, ∀ u t, x (line u o t) = x u + t • spur i c o.2

private lemma update_prod {b : ι → ℝ} (hb : ∀ i, 1 ≤ b i) (hm : 1 ≤ M) (i : ι) :
    (∏ j, Function.update b i M j) ≤ M * ∏ j, b j := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),Function.update_self]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hm)
  rw [Finset.prod_congr (s₂ := Finset.univ.erase i) (g := b) rfl
    (fun j hj => Function.update_of_ne (Finset.mem_erase.mp hj).1 M b)]
  conv_rhs => rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact le_mul_of_one_le_left (Finset.prod_nonneg fun j _ => zero_le_one.trans (hb j)) (hb i)

private lemma iterated (hf : LocallyIntegrable F volume) (hk : 0 ≤ K) (bound : ∀ x, |F x| ≤ K)
    (hr : 0 < r) (hm : 1 ≤ M) (hd : 1 ≤ D) (cost : |r⁻¹*c| * M ≤ D)
    (move : Moves c x) (X : Cloud) (g : ι → Plane → ℝ) (b : ι → ℝ)
    (hg : ∀ i, Shape M k (g i)) (hb : ∀ i, 1 ≤ b i)
    (mass : ∀ i, (∫ y, ‖g i y‖) ≤ b i * unitMass) :
    Bound X k (fun u => (F ⋆[times] bundle r g) (x u)) (D^k*((∏ i, b i)*K)) := by
  have dp := zero_lt_one.trans_le hd
  induction k generalizing g b with
  | zero =>
    rw [Bound,pow_zero,one_mul]
    exact conv_bound hr hg hk mass bound _
  | succ k ih =>
    have bn : 0 ≤ ∏ i, b i := Finset.prod_nonneg fun i _ => zero_le_one.trans (hb i)
    have nonneg : 0 ≤ D^(k+1)*((∏ i, b i)*K) := by positivity
    have result (o : Dir) : ∃ G : Fun, Bound X k G (D^(k+1)*((∏ i, b i)*K)) ∧
        ∀ u, HasDerivAt (fun t => (F ⋆[times] bundle r g) (x (line u o t))) (G u) 0 := by
      rcases move o with fixed|⟨i,shift⟩
      · refine ⟨fun _ => 0,(zero_bound X k).weaken nonneg,fun u => ?_⟩
        simp only [fixed]
        exact hasDerivAt_const _ _
      obtain ⟨h,dh,sh⟩ := (hg i).2 o.2
      let g' := Function.update g i h
      let b' := Function.update b i M
      have sg (j) : Shape M k (g' j) := by
        by_cases e : j = i
        · simpa [g',e] using sh
        simpa [g',e] using (hg j).down
      have sb (j) : 1 ≤ b' j := by
        by_cases e : j = i
        · simpa [b',e] using hm
        simpa [b',e] using hb j
      have sm (j) : (∫ y, ‖g' j y‖) ≤ b' j * unitMass := by
        by_cases e : j = i
        · simpa [g',b',e] using sh.size.mass
        simpa [g',b',e] using mass j
      refine ⟨_,(scale_bound (ih g' b' sg sb sm) (r⁻¹*c)).weaken ?_,fun u => ?_⟩
      · calc
          _ ≤ |r⁻¹*c| * (D^k * ((M * ∏ i, b i)*K)) := by
            have le : (∏ j, b' j) ≤ M * ∏ j, b j := update_prod hb hm i
            gcongr
          _ = (|r⁻¹*c| * M)*(D^k*((∏ i, b i)*K)) := by ring
          _ ≤ D*(D^k*((∏ i, b i)*K)) := mul_le_mul_of_nonneg_right cost (by positivity)
          _ = _ := by rw [pow_succ']; ring
      simp only [shift]
      exact conv_deriv hf hr c hg i o.2 dh (x u)
    rw [Bound]
    refine ⟨(conv_bound hr hg hk mass bound _).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hd)),fun o _ => ?_,fun o _ => ?_⟩
    · obtain ⟨_,_,h⟩ := result o
      exact .of_forall fun u => (h u).differentiableAt
    obtain ⟨_,s,h⟩ := result o
    exact s.congr (.of_forall fun u => (h u).deriv.symm)

theorem smooth_integral (hf : LocallyIntegrable F volume) (hk : 0 ≤ K) (bound : ∀ x, |F x| ≤ K)
    (hr : 0 < r) (hm : 1 ≤ M) (shape : Shape M k (kernel 1))
    (hd : 1 ≤ D) (cost : |r⁻¹*c| * M ≤ D) (move : Moves c x) (X : Cloud) :
    Bound X k (fun u => ∫ y : ι → Plane,
      (∏ i, kernel r (y i) / (∫ w, kernel r w)) * F (x u + y)) (D^k*K) := by
  have jet := iterated hf hk bound hr hm hd cost move X (fun _ => kernel 1) (fun _ => 1)
    (fun _ => shape) (fun _ => le_rfl) (fun _ => unit_norm)
  rw [Finset.prod_const_one,one_mul] at jet
  refine jet.congr (.of_forall fun u => ?_)
  dsimp only
  rw [MeasureTheory.convolution_def,← integral_add_left_eq_self _ (x u)]
  refine integral_congr_ae (.of_forall fun y => ?_)
  change F (x u + y) * bundle r (fun _ => kernel 1) (x u - (x u + y)) = _
  rw [mul_comm,show x u - (x u + y) = -y by abel]
  simp only [bundle,factor,Pi.neg_apply,rescale hr]
  simp only [kernel,norm_neg]

end Orient.Swap.Jet.LocalBound
