import Order.JetConnect

/-! Compare two small moves without choosing coordinates on either
boundary of the period. Rebase on the full marked cloud, even for moves
which fix the integration labels. -/
noncomputable section
open LJ LJ.Local Set Filter Topology
open scoped Classical
namespace Orient.Swap.Jet
open Concrete

variable {p : Period} {Y C A : Cloud} {u v : Map} {x : Plane} {η δ : ℝ} {j : ℕ} {r : Run}

def admissibleMove (p : Period) (Y : Cloud) (η δ : ℝ) (u : Map) :=
  Ready p Y u ∧ separated p η (Run.move p u Y) ∧ ∀ b ∈ Y, ‖u b.1-b.1‖ ≤ δ

lemma near_move (hη : 0 < η) (sep : separated p η Y) (pos : 0 < δ) :
    ∀ᶠ u in 𝓝 (id : Map), admissibleMove p Y η δ u := by
  have d : ∀ᶠ u in 𝓝 (id : Map), ∀ b ∈ Y, ‖u b.1-b.1‖ ≤ δ := by
    refine Y.eventually_all.mpr fun b _ => ?_
    have c : Continuous (fun u : Map => ‖u b.1-b.1‖) := by fun_prop
    exact c.continuousAt.eventually (ge_mem_nhds (by simpa using pos : ‖id b.1-b.1‖ < δ))
  exact ((separation_near hη sep).and d).mono fun _ h => ⟨h.1.1,h.1.2,h.2⟩

lemma moved_positions (p : Period) (u : Map) (Y : Cloud) :
    (Run.move p u Y).image Prod.fst = (Y.image Prod.fst).image (p.wrap ∘ u) := by
  rw [Run.move,Finset.image_image,Finset.image_image]
  rfl

lemma rebase_point (h : Ready p Y u) (hx : x ∈ Y.image Prod.fst) (v : Map) :
    rebase p Y u v (p.wrap (u x)) = p.wrap (u x) + (v x - u x) := by
  have g : ∃ y ∈ Y.image Prod.fst, p.wrap (u y) = p.wrap (u x) := ⟨_,hx,rfl⟩
  rw [rebase,dite_eq_left g,h g.choose_spec.1 hx g.choose_spec.2]

lemma admissibleMove.change (a : admissibleMove p Y η δ u) (b : admissibleMove p Y η δ v) :
    admissibleMove p (Run.move p u Y) η (δ+δ) (rebase p Y u v) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy eq
    simp only [Finset.mem_coe,moved_positions] at hx hy
    obtain ⟨x,mx,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y,my,rfl⟩ := Finset.mem_image.mp hy
    simp only [Function.comp_apply,rebase_apply a.1 mx,rebase_apply a.1 my] at eq
    rw [show x = y from b.1 mx my eq]
  · rw [move_rebase a.1 (Finset.Subset.refl Y)]
    exact b.2.1
  intro w hw
  obtain ⟨w,mw,rfl⟩ := Finset.mem_image.mp hw
  dsimp only
  rw [rebase_point a.1 (Finset.mem_image_of_mem _ mw),add_sub_cancel_left]
  exact (norm_sub_le_norm_sub_add_norm_sub _ w.1 _).trans
    (add_le_add (b.2.2 w mw) ((norm_sub_rev ..).le.trans (a.2.2 w mw)))

lemma rebase_site (h : Ready p Y u) (dom : ∀ b ∈ Y, b.1 ∈ p.domain)
    (hx : x ∈ support p (Run.move p u Y)) (v : Map) :
    liftMotion p v (liftMotion p (rebase p Y u id) x) = liftMotion p (rebase p Y u v) x := by
  have md : ∀ b ∈ Run.move p u Y, b.1 ∈ p.domain := by
    intro b hb
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hb
    exact wrap_mem ..
  have m := (support_wrap md x).mp hx
  rw [moved_positions] at m
  obtain ⟨z,hz,e⟩ := Finset.mem_image.mp m
  change p.wrap (u z) = p.wrap x at e
  have dz : z ∈ p.domain := by
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hz
    exact dom _ hb
  have undo : p.wrap (liftMotion p (rebase p Y u id) x) = z := by
    rw [liftMotion_wrap,← e,rebase_apply h hz,id_eq,wrap_id dz]
  rw [liftMotion,undo,liftMotion,liftMotion,← e,rebase_point h hz,rebase_point h hz,id_eq]
  abel

lemma moved_change (h : Ready p Y u) (s : C ⊆ Y) (z : Plane) (f : r.labels j C) (v : Map) :
    moved r j p z (Run.move p u C) (relabel r j p f.val u) (rebase p Y u v) =
      moved r j p z C f.val v := by
  refine Prod.ext rfl (Prod.ext (move_rebase h s v) ?_)
  funext i
  by_cases hi : i ∈ r.band j
  · obtain ⟨x,hx,e⟩ := f.property.2.1 i hi
    simp only [moved,relabel,ite_eq_left hi,e]
    exact rebase_apply h (Finset.mem_image_of_mem _ (s hx)) _
  simp [moved,hi]

lemma moved_self (dom : ∀ b ∈ C, b.1 ∈ p.domain) (z : Plane) (f : r.labels j C) :
    moved r j p z C f.val id = (z,C,f.val) := by
  refine Prod.ext rfl (Prod.ext (move_id dom) ?_)
  funext i
  by_cases hi : i ∈ r.band j
  · obtain ⟨x,hx,e⟩ := f.property.2.1 i hi
    simp only [moved,ite_eq_left hi,e,id_eq,wrap_id (dom _ hx)]
  exact (ite_eq_right hi).trans (f.property.2.2 _ hi).symm

lemma completion_sites {a : Params} {ν : Channel} {F : Patch} {o : Bool}
    (h : F ∈ completions a j p ν A o) :
    ∀ i ∈ extend (patch (a.R j) o), F i ∈ support p (ν.2.1 ∪ A) := by
  intro i m
  obtain ⟨x,hx,e,_⟩ := h.2.2.2.2.2.2.1 i m
  rw [← e]
  exact in_support hx (completion_dom h x hx) _

lemma broad_perturb {a : Params} {ν : Channel} {F G : Patch} {o : Bool}
    (ht : 0 < a.τ) (h : FacesGood (wider a) (K₀ a) (patch (a.R j) o) G)
    (g : F ∈ completions a j p ν A o)
    (small : ∀ i ∈ extend (patch (a.R j) o), ‖F i-G i‖ ≤ a.τ/4) :
    broad a j p ν A o F := by
  refine ⟨g,fun i hi k => ?_⟩
  have b (k : Fin 6) : ‖F (i+eu k)-F i-(G (i+eu k)-G i)‖ ≤ a.τ/4+a.τ/4 := by
    rw [sub_sub_sub_comm]
    exact (norm_sub_le ..).trans
      (add_le_add (small _ (spoke_mem hi k)) (small _ (Finset.mem_union_left _ hi)))
  have e : ‖rot6 (G (i+eu k)-G i)-rot6 (F (i+eu k)-F i)‖ ≤ a.τ/4+a.τ/4 := by
    rw [← map_sub,LinearIsometryEquiv.norm_map,norm_sub_rev]
    exact b k
  have a₁ := norm_sub_le_norm_sub_add_norm_sub (F (i+eu (k+1))-F i)
    (G (i+eu (k+1))-G i) (rot6 (F (i+eu k)-F i))
  have a₂ := norm_sub_le_norm_sub_add_norm_sub (G (i+eu (k+1))-G i)
    (rot6 (G (i+eu k)-G i)) (rot6 (F (i+eu k)-F i))
  have g := h i hi k
  change _ ≤ 6/5*(2*a.τ)*K₀ a at g
  change _ ≤ 6/5*(2*(2*a.τ))*K₀ a
  linarith only [b (k+1),a₁,a₂,e,g,ht,le_mul_of_one_le_right ht.le (K_large a)]

end Orient.Swap.Jet
