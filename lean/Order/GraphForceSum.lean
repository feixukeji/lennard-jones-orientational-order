import Order.GroupTests

noncomputable section
open LJ Real Finset MeasureTheory Filter
open scoped Classical
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Cpl

variable {b : Record} {p : Period} {y : b.Space} {l q c A : ℝ}

def tailDrive (G : Net b p y l q) (a : Params) (U : Correction) (n : ℕ)
    {m : ℕ} (S : Finset Lattice) (T : ℝ) (J : Finset ℕ) (W : Finset (TestIndex b m))
    (z v : InputVec b) :=
  (∑ h ∈ S, G.rootDrive a (G.pairRoots T h) h z v) + G.longItems a U J z v +
    G.wallDrive a n W z v

theorem graph_force_sum (w : Window) (hc : 0 < c) :
    ∃ K : ℝ → ℝ, (∀ A ≥ 1, 0 < K A) ∧ ∀ᶠ a in table w, ∀ A ≥ 1, ∀ U H, Regular a.η H U →
      PlaneNorm a.η U a.normBudget → 0 ≤ a.normBudget →
      ∀ l ∈ interval a.w, ∀ {b : Record} {p : Period} {y : b.Space} {C t : ℝ}
      {G : Net b p y l a.analytic} {m n : ℕ} {I : Finset (TestIndex b m)} {F : b.Space → ℝ},
      G.bounds false c C F → 0 < C → ∀ P : MassPath (G.lattice F a n I), 0 < t →
      (b.placed p y).card = b.fixed+b.free → b.K.Nonempty →
      b.K = univ.image (fun j => p.wrap (b.pin j)) →
      0 < a.b → 0 < a.β → 1 ≤ c*a.b^2/18432*a.β → 768 ≤ a.b^2*a.β →
      (∀ i ∈ I, G.chartAt (G.root i.1) (8*2^i.2.1.val)) →
      ∀ {M N : ℕ} {D : Finset Lattice} {s : G.Sites} {f : Lattice → Fin N}
      {E : Vec (N*2) →ₗᵢ[ℝ] InputVec b}, 0 < M → G.distance s ≤ A*M →
      G.openAt s M → D ⊆ ball M → D.card ≤ M^2 → G.Reads D s f E →
      ∀ r, 1 ≤ r → ∀ J : Finset ℕ, (∀ k ∈ J, r ≤ (2:ℝ)^k) →
      ∀ S : Finset Lattice, (∀ v ∈ S, r ≤ ‖pt v‖) → ∀ T : ℝ, ∀ W ⊆ I,
      (∀ i ∈ W, r ≤ (2:ℝ)^i.2.1.val) →
      ∃ g, Budget (probability (P.energy t)) g (K A*M^2/(r^5*√r)) ∧
        ∀ z, normSq (fun i => G.tailDrive a U n S T J W z (E (Block.coord D f i))) ≤ g z := by
  obtain ⟨K,hK,lists⟩ := graph_long_lists w hc
  obtain ⟨B,hB,pairs⟩ := graph_long_pairs w hc
  obtain ⟨V,hV,walls⟩ := long_wall_budget
  refine ⟨fun A => 3*(2*(B+V)+K A),fun A ha => by have := hK A ha; positivity,?_⟩
  filter_upwards [lists,pairs] with a list pair
  intro A ha U H reg norm hn l mem b p y C t G m n I F bound hC P ht card pin fixed hb hβ rate big
    chart M N D s f E hm upper openP sub size read r hr J hj S hs T W hw far
  let L := K A
  have hL : 0 < L := hK A ha
  have rp := zero_lt_one.trans_le hr
  obtain ⟨g,pg,major⟩ := list A ha U H reg norm hn l mem bound hC P ht card pin fixed hm upper
    openP sub read r rp J hj
  let dir (i : Block.Index D) := E (Block.coord D f i)
  have each (i : Block.Index D) :
      ∃ h, Budget (probability (P.energy t)) h ((B+V)/r^6) ∧
        ∀ z, G.tailDrive a U n S T J W z (dir i) ^ 2 ≤
          3*(h z + G.longItems a U J z (dir i) ^ 2) := by
    have hv := Block.slot_mem D i
    obtain ⟨j,_,mapped⟩ := mem_image.mp (openP.2 _ (sub hv))
    have unit : singleSite j (dir i) ∧ ‖dir i‖ ≤ 1 :=
      read_single read hv mapped (Block.slot D i).2
    obtain ⟨u,pu,bu⟩ := pair l mem bound hC P ht j r rp S hs
    obtain ⟨v,pv,bv⟩ := walls bound hc hC hb hβ rate big chart P ht j r rp
    rw [add_div]
    refine ⟨_,pu.add pv,fun z => ?_⟩
    have step {x y z X Z : ℝ} (ex : x^2 ≤ X) (ez : z^2 ≤ Z) :
        (x+y+z)^2 ≤ 3*(X+Z+y^2) := by
      linarith only [ex,ez,sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (y-z)]
    exact step (bu z (G.pairRoots T) _ unit.1 unit.2) (bv _ unit.1 unit.2 W hw far z)
  choose h pay cost using each
  have total := Budget.sum (s := univ) fun i _ => pay i
  have scale : r^5*√r ≤ r^6 := by
    rw [pow_succ r 5]
    exact mul_le_mul_of_nonneg_left (sqrt_le_self_iff.mpr (.inr hr)) (by positivity)
  have slots : (D.card:ℝ) ≤ (M:ℝ)^2 := by exact_mod_cast size
  refine ⟨_,((total.add pg).mul (by norm_num : (0:ℝ) ≤ 3)).mono ?_,?_⟩
  · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
    calc
      _ ≤ 3*((M:ℝ)^2*2*((B+V)/(r^5*√r)) + L*M^2/(r^5*√r)) := by
        gcongr
      _ = _ := by unfold L; ring
  intro z
  unfold normSq
  refine (sum_le_sum fun i _ => cost i z).trans ?_
  rw [← mul_sum,sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (major z)) (by norm_num)

end Orient.Vib.Pinned.Net
