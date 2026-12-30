import Order.ListMoments

/-! From a positive mass down to zero on a pinned graph. It suffices
to use the pointwise variance bound below the inverse area scale. -/
noncomputable section
open LJ Real Finset MeasureTheory
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l c C t : ℝ} {F : b.Space → ℝ}
  {a : Params} {G : Net b p y l a.analytic} {m : ℕ} {I : Finset (TestIndex b m)} {n M : ℕ}

lemma unflatten_mass (b : Record) (z : InputVec b) :
    ∑ i, ‖(flatten b).symm z i‖^2 = ‖z‖^2 := by
  have e := Equiv.sum_comp (finProdFinEquiv : Fin b.free × Fin 2 ≃ Fin (b.free*2))
    (fun j => ‖z j‖^2)
  rw [Fintype.sum_prod_type] at e
  simp only [EuclideanSpace.norm_sq_eq]
  exact e

lemma depth_upper (hl : 0 < l) (hp : p.L = M*l) (pin : b.K.Nonempty)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j))) (x : Plane) :
    0 ≤ depth p b.K l x ∧ depth p b.K l x ≤ 2*M := by
  obtain ⟨j,e⟩ := depth_pin hl pin fixed x
  refine ⟨nonneg_of_mul_nonneg_left ((p.sep_nonneg _ _).trans_eq e) hl,?_⟩
  apply le_of_mul_le_mul_right _ hl
  rw [← e,mul_assoc,← hp]
  exact Rec.diameter p _ _

lemma graph_trace (hl : 0 < l) (hp : p.L = M*l) (hm : 0 < M)
    (hq : a.analytic ≤ 1/100) (tc : TightCoverage a.analytic)
    (buf : 1024 ≤ a.buffer) (ok : Buffered a p b y l)
    (card : (b.placed p y).card = b.fixed+b.free) (pin : b.K.Nonempty)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j)))
    (bound : G.bounds false c C F) (hc : 0 < c) (hC : 0 < C)
    (P : MassPath (G.lattice F a n I)) (ht : 0 < t) :
    P.tr t ≤ b.free * (2*pointConstant * (1+log (1+2*(M:ℝ))) / (c+t/6)) := by
  have low : l ≤ p.L := hp.symm ▸ le_mul_of_one_le_left hl.le (by exact_mod_cast hm)
  have site (i : Fin b.free) (_ : i ∈ univ) :
      Cpl.Budget (probability (P.energy t)) (fun z => ‖(flatten b).symm z i‖^2)
        (2*pointConstant * (1+log (1+2*(M:ℝ))) / (c+t/6)) := by
    obtain ⟨nn,up⟩ := depth_upper hl hp pin fixed (y i)
    refine (point_variance hl low hq tc buf ok card pin fixed bound hc hC P ht i).mono ?_
    have := pointConstant_pos
    gcongr
  have h := (Cpl.Budget.sum site).2
  simpa only [MassPath.tr,fieldMoment,unflatten_mass,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul] using h

lemma low_graph (hl : 0 < l) (hp : p.L = M*l) (hm : 0 < M)
    (hq : a.analytic ≤ 1/100) (tc : TightCoverage a.analytic)
    (buf : 1024 ≤ a.buffer) (ok : Buffered a p b y l)
    (card : (b.placed p y).card = b.fixed+b.free) (pin : b.K.Nonempty)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j)))
    (bound : G.bounds false c C F) (hc : 0 < c) (hC : 0 < C)
    (P : MassPath (G.lattice F a n I)) (ht : 0 < t) (hs : t ≤ startMass M) :
    P.logZ t ≤ P.logZ (startMass M) +
      ((b.free:ℝ)/(M:ℝ)^2)*(pointConstant/c)*(1+log (1+2*(M:ℝ))) := by
  have h := P.support ht _ le_rfl _ hs
  have hh := graph_trace hl hp hm hq tc buf ok card pin fixed bound hc hC P ht
  let R := 1+log (1+2*(M:ℝ))
  have r : 0 ≤ R := add_nonneg zero_le_one (log_nonneg (le_add_of_nonneg_right (by positivity)))
  have := pointConstant_pos
  have le : P.tr t ≤ b.free*(2*pointConstant*R/c) :=
    hh.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hc
      (le_add_of_nonneg_right (by positivity))) (Nat.cast_nonneg _))
  rw [add_comm,← sub_le_iff_le_add]
  refine h.trans ((mul_le_mul_of_nonneg_left le (sub_nonneg.mpr hs)).trans
    ((mul_le_mul_of_nonneg_right (sub_le_self (startMass M) ht.le) (by positivity :
      0 ≤ b.free*(2*pointConstant*R/c))).trans_eq ?_))
  unfold startMass R
  ring

end Orient.Vib.Pinned.Net
