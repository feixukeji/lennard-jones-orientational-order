import Orient.Vib.Mod.Dual
import Orient.Vib.Fin.Pair

/-! The same Euclidean chart on two different tori. The only geometric
inputs for the terminal box are injectivity, adjacency and the two counts. -/
noncomputable section
open LJ LJ.Local Real MeasureTheory Finset Orient.Concrete Orient.Vib.FinVol Orient.Vib.Cpl
open scoped RealInnerProductSpace
namespace Orient.Vib.Mod

variable {M N d : ℕ}

def axis (i : Fin N) (j : Fin 2) : Vec (N*2) :=
  EuclideanSpace.single (finProdFinEquiv (i,j)) 1

def idx (i : Sites M) (j : Fin 2) : Fin (dim M) := finProdFinEquiv (finProdFinEquiv i,j)

def code (r : Fin N ↪ Sites M) (i : Fin (N*2)) : Fin (dim M) :=
  idx (r (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2

lemma code_inj (r : Fin N ↪ Sites M) : Function.Injective (code r) := by
  intro i j e
  have a := finProdFinEquiv.injective e
  apply finProdFinEquiv.symm.injective
  have b := congrArg Prod.snd a
  exact Prod.ext (r.injective (finProdFinEquiv.injective (congrArg Prod.fst a))) b

def embed (r : Fin N ↪ Sites M) : Vec (N*2) →ₗᵢ[ℝ] Vec (dim M) where
  toFun u := ∑ i, EuclideanSpace.single (code r i) (u i)
  map_add' := by intro u v; simp [PiLp.single_add,sum_add_distrib]
  map_smul' := by
    intro t u
    rw [RingHom.id_apply,smul_sum]
    apply sum_congr rfl
    intro i _
    ext j
    simp
  norm_map' := by
    intro u
    let y := ∑ i, EuclideanSpace.single (code r i) (u i)
    have a (j) : y (code r j) = u j := by
      simp [y,Pi.single_apply,(code_inj r).eq_iff]
    apply (pow_left_inj₀ (norm_nonneg y) (norm_nonneg u) two_ne_zero).mp
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
    change ⟪∑ i, EuclideanSpace.single (code r i) (u i),y⟫ = _
    rw [sum_inner,PiLp.inner_apply]
    apply sum_congr rfl
    intro i _
    rw [EuclideanSpace.inner_single_left,a]
    simp [pow_two]

lemma axis_value (r : Fin N ↪ Sites M) (i : Fin N) (j : Fin 2) (z : Vec (dim M)) :
    ⟪embed r (axis i j),z⟫ = (pack M).symm z (r i) j := by
  have e : embed r (axis i j) = EuclideanSpace.single (idx (r i) j) 1 := by
    change ∑ h, EuclideanSpace.single (code r h) (axis i j h) = _
    rw [sum_eq_single (finProdFinEquiv (i,j))]
    · simp only [axis,PiLp.single_eq_same,code,Equiv.symm_apply_apply]
    · intro h _ hne
      simp [axis,hne]
    simp
  rw [e,EuclideanSpace.inner_single_left]
  simp only [starRingEnd_apply,star_trivial,one_mul]
  rfl

def region {n p : ℕ} (v : Fin n → Fin N) (e : Fin p → Fin n × Fin n) : Box (N*2) :=
  ⟨n,p,fun i => axis (v i),e⟩

def Adjacent {n p : ℕ} (r : Fin N ↪ Sites M) (v : Fin n → Fin N)
    (e : Fin p → Fin n × Fin n) :=
  ∀ i, ∃ j : Fin 6, ∀ u : Field M,
    u (r (v (e i).1)) = periodic u (r (v (e i).2)) (eu j)

variable {a : Params} {U : Correction} {x c C t B : ℝ}

lemma Valid.terminal (p : Valid a U x c C M) (k n : ℕ) (ht : 0 < t)
    (r : Fin N ↪ Sites M) {m l : ℕ} {v : Fin m → Fin N} {e : Fin l → Fin m × Fin m}
    (adj : Adjacent r v e) (hb : 1 ≤ B) (hc : 1 ≤ B*c) :
    let H := p.chart k n ht (embed r)
    (∀ i, H.dual B ((region v e).diff i)) ∧
    ∀ i, H.dual (B/(2*t)) ((region v e).absDir i) := by
  intro H
  have b := zero_lt_one.trans_le hb
  constructor
  · rintro ⟨i,j⟩ z w
    let u := (pack M).symm w
    obtain ⟨d,q⟩ := adj i
    have le : ‖u (r (v (e i).1))-u (r (v (e i).2))‖^2 ≤ edges u := by
      rw [q u]
      simpa only [edge,zero_add,at_zero] using spoke_bound u (r (v (e i).2)) d 0
    change ⟪embed r (axis (v (e i).1) j-axis (v (e i).2) j),w⟫^2 ≤
      B*D₂ (potential a U k x n t 0) z w w
    rw [map_sub,inner_sub_left,axis_value,axis_value,← sq_abs]
    refine (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le
      (u (r (v (e i).1))-u (r (v (e i).2))) j) 2).trans (le.trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (p.lower k n t 0 z w) b.le)
    rw [mul_add,← mul_assoc]
    exact le_add_of_le_of_nonneg (le_mul_of_one_le_left (edges_nn _) hc) (by positivity)
  rintro ⟨i,j⟩ z w
  change ⟪embed r (axis (v i) j),w⟫^2 ≤ B/(2*t)*D₂ (potential a U k x n t 0) z w w
  rw [axis_value,← sq_abs]
  have e : ‖(pack M).symm w (r (v i))‖^2 ≤ ‖w‖^2 :=
    (single_le_sum (f := fun y => ‖(pack M).symm w y‖^2) (fun _ _ => sq_nonneg _)
      (mem_univ _)).trans_eq (unpack_sq w)
  refine (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le ((pack M).symm w (r (v i))) j)
    2).trans (e.trans ?_)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  have q := (le_add_of_nonneg_left (mul_nonneg p.forms.lo.le (edges_nn _))).trans
    (p.lower k n t 0 z w)
  exact q.trans (le_mul_of_one_le_left ((by positivity : 0 ≤ 2*t*‖w‖^2).trans q) hb)

end Orient.Vib.Mod
