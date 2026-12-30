import Orient.Swap.Str.Position
import Orient.Swap.Str.WallSum
import Orient.Swap.Str.Smooth

/-! Single conditioning: one set controls all levels, with an explicit
entropy loss and the mean estimate required by both `Sample`s. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Orient.Concrete
open scoped Classical
namespace Orient.Swap.Str

def clearance (R : ℕ) := (R:ℝ)^(-(1/16:ℝ))

lemma clearance_small (K : ℝ) : ∀ᶠ R : ℕ in atTop,
    clearance R ∈ Ioc (0:ℝ) (1/2) ∧ K*(R:ℝ)^2*(clearance R)^40 < 1 := by
  have k := tendsto_natCast_atTop_atTop (R := ℝ)
  have c := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/16)).comp k
  have t := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).comp k).const_mul K
  rw [mul_zero] at t
  filter_upwards [c.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    t.eventually (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1)),eventually_gt_atTop (0:ℕ)] with R a b hr
  refine ⟨⟨by unfold clearance; positivity,a⟩,?_⟩
  rw [clearance,← Real.rpow_mul_natCast (by positivity),mul_assoc,
    ← Real.rpow_natCast (R:ℝ) 2,← Real.rpow_add (by positivity)]
  rw [show (↑(2:ℕ):ℝ)+ -(1/16:ℝ)*(40:ℕ) = -(1/2:ℝ) by norm_num]
  exact b

def ColdEnough (a : Params) (c K : ℝ) :=
  (∃ D, Dual a.Nstar D ∧ 8*series 1*D/c ≤ a.β*a.lam^2) ∧
  ∀ j, let R := a.R j
    0 < R ∧ 40000*(R:ℝ)^2*Real.exp (-tailSize c R) ≤ 1/4 ∧
      clearance R ∈ Ioc (0:ℝ) (1/2) ∧ K*(R:ℝ)^2*(clearance R)^40 < 1

lemma cold_enough (w : Window) {c : ℝ} (hc : 0 < c) (K : ℝ) :
    ∀ᶠ a in table w, Numeric a → ColdEnough a c K := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_gt_atTop (0:ℕ)).and
    ((tail_small hc).and (clearance_small K)))
  have t : ∀ᶠ a in table w, (N:ℝ) ≤ a.β := by
    apply table_iff.mpr
    exact .of_forall fun _ => .of_forall fun _ _ _ _ _ _ _ => .of_forall fun _ =>
      (eventually_ge_atTop (N:ℝ)).mono fun _ h _ _ => h
  filter_upwards [t,average_scale w c] with a h g
  intro n
  refine ⟨g,fun j => hN _ ?_⟩
  have b : 1 ≤ a.β := by linarith [n.big,n.cold]
  exact_mod_cast (show (N:ℝ) ≤ a.R j by nlinarith [initial_le n j])

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {d j : ℕ} {a : Params} {G : Gibbs d} {c K : ℝ} {I : Finset ι}
  {L : ι → Vec d → E} {α s : ι → ℝ} {u : Lattice → ι → ℝ}

def Conditioned (Y : Ideal a j G c) (K : ℝ) (I : Finset ι) (L : ι → Vec d → E)
    (s : ι → ℝ) (u : Lattice → ι → ℝ) (A : Set (Vec d)) :=
  MeasurableSet A ∧ 1/2 ≤ G.P.real A ∧
  (∀ x ∈ A, x ∈ G.support ∧ x ∈ Positions Y ∧
    (∀ i ∈ I, clearance (a.R j) < 1-‖L i x‖) ∧
    (∑ v ∈ Concrete.square (a.M j), column I L (u v) s x ^ 4) ≤ K*(a.R j:ℝ)^2) ∧
  ∀ (m n : ℕ) (both : Bool) (F : Coordinates a j (m+1) both),
    strips (a.R j) (m+1) both ⊆ region (a.R j) n → ∀ B ∈ F.blocks,
    (∫ z, ‖mean B z‖^2 ∂(cond G.P A).map (cut (region (a.R j) n) ∘ Y.read)) ≤
      a.β*a.lam^2*(1+(↑(m+1:ℕ):ℝ))

theorem conditioning (mt : MidpointTransport) (Y : Ideal a j G c)
    (hc : 0 < c) (hk : 0 < K) (h : ColdEnough a c K) (w : Walls G I L α)
    (hw : ∀ v ∈ Concrete.square (a.M j), ∀ i ∈ I, 0 ≤ u v i)
    (budget : (∑ i ∈ I, wallConstant*Real.exp (-α i/32)) +
      (∑ v ∈ Concrete.square (a.M j), columnCost I (u v) s α) ≤ K*(a.R j:ℝ)^2/4) :
    ∃ A, Conditioned Y K I L s u A := by
  obtain ⟨r,b,d,sm⟩ := h.2 j
  obtain ⟨A,m,half,legal⟩ := select mt w hw (by positivity : 0 < K*(a.R j:ℝ)^2) d sm budget
    (pos_meas Y) (position_mass mt Y hc r b)
  obtain ⟨D,hd,hb⟩ := h.1
  exact ⟨A,m,half,legal,fun _ _ _ F sub => Y.averages mt hc hd hb F sub half⟩

end Orient.Swap.Str
