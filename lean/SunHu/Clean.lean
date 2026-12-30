import SunHu.Link

/-! The periodic graph from the actual unit-circle order and squared
relative lengths. Every error below is evaluated at the original spacing. -/
open LJ LJ.Local Finset Real
open scoped ComplexConjugate Classical
noncomputable section
namespace SunHu.Rigid

def error (l q : ℝ) (X : Config) (x : Plane) := delta l q (X.shift (-x))^2
def shortfall (l q : ℝ) (ω : ℂ) (X : Config) (x : Plane) :=
  1 - (b l q X x * conj ω).re

theorem shortfall_nn {ω : ℂ} (t : ‖ω‖ = 1) (l q : ℝ) (X : Config) (x : Plane) :
    0 ≤ shortfall l q ω X x := by
  apply sub_nonneg.mpr
  apply (Complex.re_le_norm _).trans
  rw [norm_mul,Complex.norm_conj,t,mul_one]
  exact norm_b l q X x

variable {l q : ℝ} {p : Evo.Period} {X : Config}

theorem Clean.total (h : Clean l q (p.extend X))
    (lp : 0 < l) (qn : 0 ≤ q) (b : q ≤ 1/1000) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧
      (∑ x ∈ p.W.points X, shortfall l q ω (p.extend X) x) ≤
        132192 * ∑ x ∈ p.W.points X, error l q (p.extend X) x := by
  let d := fun i : Grid.Vertex p X => delta l q ((p.extend X).shift (-i.val))
  have m (i : Grid.Vertex p X) : good l q ((p.extend X).shift (-i.val)) :=
    h _ (Grid.rep_mem p X (Grid.rep_self p X i))
  have t (i : Grid.Vertex p X) : Nonempty (Rosette l (d i) (Grid.star p X l i)) := by
    have e : d i ≤ q := (delta_cut qn _).mpr (Or.inr (m i))
    have a := ((delta_cut (l:=l) (q:=q) (t:=d i) (delta_nn _ _ _)
      ((p.extend X).shift (-i.val))).mp le_rfl).resolve_left (not_not.mpr (m i))
    exact Rosette.exists_of lp (e.trans b) a (h.separated lp (by linarith) _)
  let v := fun i => Classical.choice (t i)
  let g : Atlas (Grid.Vertex p X) l :=
    ⟨lp,Grid.star p X l,d,v,Grid.go p X,Grid.reverse p X l,
      Grid.triangle p X l,Grid.connected p X v⟩
  obtain ⟨ω,u,w⟩ := g.universal
  refine ⟨ω,u,?_⟩
  simp only [←Finset.sum_coe_sort (p.W.points X)]
  apply le_trans _ w
  exact le_of_eq (sum_congr rfl fun i _ => star_loss u (m i))

theorem defect_le {ω : ℂ} (t : ‖ω‖ = 1) (l q : ℝ) (s : ℕ) (X : Config) :
    defect l q s X ≤ ∑ x ∈ (tile s).points X, shortfall l q ω X x := by
  have a := Complex.re_le_norm (G l q s X * conj ω)
  rw [norm_mul,Complex.norm_conj,t,mul_one] at a
  unfold shortfall
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,←Complex.re_sum,←sum_mul]
  exact sub_le_sub_left a _

theorem error_edits :
    ∃ K : ℝ, 0 < K ∧ ∀ (l q : ℝ), 0 < l → 0 ≤ q → q ≤ 1 →
    ∀ (s : ℕ) (X Y : Config) (F : Finset Plane), Edits l s X Y F →
    (∑ x ∈ (tile s).points Y, error l q Y x) ≤
      (∑ x ∈ (tile s).points X, error l q X x) + K*F.card := by
  obtain ⟨K,t⟩ := good_packing
  refine ⟨K+1,by positivity,?_⟩
  intro l q lp qn sm s X Y F ed
  let B := (tile s).points Y
  let v := fun x => unaffected l F x
  rw [←sum_filter_add_sum_filter_not B v]
  apply add_le_add
  · apply sum_le_sum_of_injOn id Function.injective_id.injOn
    · intro x h
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      obtain ⟨hy,he⟩ := mem_filter.mp hy
      obtain ⟨m,a⟩ := (Window.mem_points _ _ _).mp hy
      have p : y ∉ F := by
        intro f
        have k := he y f
        rw [dist_self] at k
        linarith
      have k : ‖y‖ ≤ 2*(s:ℝ) := mem_closedBall_zero_iff.mp ((tile s).bounded a)
      exact (Window.mem_points _ _ _).mpr ⟨(ed y (by linarith) p).mpr m,a⟩
    · intro x h
      obtain ⟨i,u⟩ := mem_filter.mp h
      have e := same_stars ed ((Window.mem_points _ _ _).mp i).2 u
      exact le_of_eq (by simp only [error,delta,good,id_eq,e];rfl)
    · exact fun _ _ _ => sq_nonneg _
  · let A := B.filter fun x => ¬ v x
    have e : (∑ x ∈ A, error l q Y x) = ∑ x ∈ touched l q s Y F, error l q Y x := by
      symm
      apply sum_subset
      · intro x h
        obtain ⟨m,p,_⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨m,p⟩
      · intro x h g
        obtain ⟨i,p⟩ := mem_filter.mp h
        have f : ¬good l q (Y.shift (-x)) := fun r => g (mem_filter.mpr ⟨i,p,r⟩)
        simp [error,delta,f]
    rw [e]
    apply (sum_le_card_nsmul _ _ (1:ℝ) ?_).trans
    · rw [nsmul_eq_mul,mul_one]
      have z : ((touched l q s Y F).card:ℝ) ≤ K*(F.card:ℝ) := by
        exact_mod_cast t Y l q lp s F
      linarith [Nat.cast_nonneg (α:=ℝ) F.card]
    intro x _
    have b : delta l q (Y.shift (-x)) ≤ q := (delta_cut qn _).mpr (Classical.em _).symm
    exact pow_le_one₀ (delta_nn _ _ _) (b.trans sm)

end SunHu.Rigid

