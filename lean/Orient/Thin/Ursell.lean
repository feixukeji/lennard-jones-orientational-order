import Orient.Thin.OneBody

/-! Connected coefficients of the actual thinning integral, after the
independent discrete ranks have been integrated out. -/
noncomputable section
open Finset Filter Topology LJ LJ.Local LJ.Exp
open scoped Classical BigOperators
namespace Orient.Thin.Cluster
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} {w : Window}
  {η β μ B D : ℝ} {p : Period} {x : Args k} {y : ι → Plane} {T : Finset ι} {a : ι}

def Suitable (w : Window) (η : ℝ) := 0 < η ∧ η ≤ 1/2 ∧
  ∃ B D, Constants w B D ∧ StrongField w η (B+D+2)

theorem suitable_exists (w : Window) : ∃ η₀ : ℝ, 0 < η₀ ∧
    ∀ η, 0 < η → η ≤ η₀ → Suitable w η := by
  obtain ⟨B,D,h⟩ := constants w
  obtain ⟨t,ht,ht',hs⟩ := strong_field w (B+D+2)
  exact ⟨t,ht,fun _ hη he => ⟨hη,he.trans ht',B,D,h,hs hη he⟩⟩

theorem finite_rank_bound (h : Suitable w η) (hp : 4 < p.L) (hb : 1 ≤ β) (hm : μ ≤ w.hi)
    (hx : x ∈ sectorSet η p k) (A : Finset (Fin k))
    (hi : Function.Injective y) (hy : ∀ i, y i ∈ p.domain)
    (ha : a ∈ T) (n : ℕ) :
    |rooted (approx w β μ η p x A y n) a (T.erase a)| ≤
      Real.exp (-2*β)^T.card * forestSum (kernel6 p y) {a} (T.erase a) := by
  obtain ⟨hη,he,B,D,h,hs⟩ := h
  have h1 := h.bound hp hb hm he hi hy
    (activity_reads (α := Fin (n+1)) w β hη p x A y)
    (b := fun _ => Real.exp (-(B+D+2)*β)) (fun _ => Real.exp_pos _)
    (activity_bound hs hη hp (by linarith) hx A hy) ha
  rw [prod_const,← mul_assoc,← mul_pow,← Real.exp_add,
    show -(B+D+2)*β + (B+D)*β = -2*β by ring] at h1
  exact h1

theorem ursell_bound (h : Suitable w η) (hp : 4 < p.L) (hb : 1 ≤ β) (hm : μ ≤ w.hi)
    (hx : x ∈ sectorSet η p k) (A : Finset (Fin k))
    (hi : Function.Injective y) (hy : ∀ i, y i ∈ p.domain)
    (ha : a ∈ T) :
    |rooted (weights w β μ η p x A y) a (T.erase a)| ≤
      Real.exp (-2*β)^T.card * forestSum (kernel6 p y) {a} (T.erase a) := by
  have hinj := (separated_nearby h.1 hx).self_of_nhds
  have hl := rooted_limit (B := T.erase a) (a := a)
    (f := approx w β μ η p x A y) (g := weights w β μ η p x A y)
    fun C _ => approx_limit _ _ _ _ _ hinj hi hy C
  exact le_of_tendsto hl.abs (Eventually.of_forall (finite_rank_bound h hp hb hm hx A hi hy ha))

omit [Fintype ι] [DecidableEq ι] in
lemma weights_empty (w : Window) (β μ η : ℝ) (p : Period) (x : Args k)
    (A : Finset (Fin k)) (y : ι → Plane) : weights w β μ η p x A y ∅ = 1 := by
  have h0 : OnTorus p ∅ := by simp [OnTorus]
  simp [weights,gasWeight,p.weight_action,Period.action,
    p.energy_eq (by linarith [w.hn] : 2 < w.n) w.hm,Period.interaction,
    sites_conf h0,h0.central,kernel,factors,score,reject_empty]

omit [Fintype ι] in
theorem moment_recursion (w : Window) (β μ η : ℝ) (p : Period) (x : Args k)
    (A : Finset (Fin k)) (y : ι → Plane) (ha : a ∈ T) :
    weights w β μ η p x A y T = ∑ C ∈ (T.erase a).powerset,
      rooted (weights w β μ η p x A y) a C * weights w β μ η p x A y (T.erase a \ C) := by
  simpa only [insert_erase ha] using rooted_eq (weights_empty w β μ η p x A y) a (T.erase a)

end Orient.Thin.Cluster
