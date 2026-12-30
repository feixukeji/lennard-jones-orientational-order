import Order.PredictionGrid
import Order.LeafScales

/-! The cost of the two trees, regular leaf predictions and small leaf
grids in Lemma 4.2. The child alphabet is independent of the diameter
of the component, even for trees winding around a period. -/
noncomputable section
open LJ Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {r : Run} {j : ℕ} {p : Period} {X Y : Cloud} {Q : Cell}

def steps (r : Run) (j : ℕ) (p : Period) (X : Cloud) :=
  let V := vertices r j p X
  V.image fun Q =>
    let B := parent V p Q
    let ref := if Q = root V p Q then 0 else
      predict r.a (side (r.a.M j) B) (prediction r j p B X) 0
    (Q,increment r.a (side (r.a.M j) Q) (prediction r j p Q X) ref)

def dots (r : Run) (j : ℕ) (p : Period) (X : Cloud) :=
  ((leaves r.a (r.a.M j) p (fixed r j p X)).filter fun Q =>
    side (r.a.M j) Q < Code.threshold r.a).biUnion fun Q =>
    (candidates r j p X Q).image fun i => (Q,i.1)

def layout (r : Run) (j : ℕ) (p : Period) (X : Cloud) :=
  (treeData r j p X,leaves r.a (r.a.M j) p (fixed r j p X),vertices r j p X,
    occupied r j p X,dots r j p X,fun Q => prediction r j p Q X)

private lemma increment_inj {a : Params} {u : ℝ} {d e : Lattice × ℤ} {z : Plane}
    (h : increment a u d z = increment a u e z) : d = e :=
  Prod.ext (sub_left_inj.mp (Prod.mk.inj h).1) (Prod.mk.inj h).2

theorem steps_decode (v : vertices r j p X = vertices r j p Y)
    (e : steps r j p X = steps r j p Y) (Q : Cell) :
    prediction r j p Q X = prediction r j p Q Y := by
  by_cases h : Q ∈ vertices r j p Y
  swap
  · simp [prediction,charts,v,h]
  unfold steps at e
  dsimp only at e
  rw [v] at e
  let V := vertices r j p Y
  suffices ∀ n, ∀ B ∈ V, depth V p B = n →
      prediction r j p B X = prediction r j p B Y from this _ Q h rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B m d
    have get {f g : Cell → Lattice × ℤ}
        (t : V.image (fun q => (q,f q)) = V.image (fun q => (q,g q))) : f B = g B := by
      have u := Finset.mem_image_of_mem (fun q => (q,f q)) m
      rw [t] at u
      obtain ⟨q,_,eq⟩ := Finset.mem_image.mp u
      obtain ⟨rfl,k⟩ := Prod.mk.inj eq
      exact k.symm
    have t := get e
    by_cases rootB : B = root V p B
    · rw [ite_eq_left rootB,ite_eq_left rootB] at t
      exact increment_inj t
    obtain ⟨edgeB,step⟩ := parent_step m rootB
    have a := ih _ (by omega : depth V p (parent V p B) < n) _ edgeB.2.1 rfl
    rw [ite_eq_right rootB,ite_eq_right rootB,a] at t
    exact increment_inj t

private lemma step_bound (R : Ready r j) (hx : r.admissible j p X)
    (pr : Predictions r j p X) (hp : 0 < prec r.a) (hs : prec r.a ≤ 1/1000) :
    steps r j p X ⊆ envelope r j p X ×ˢ predGrid r.a := by
  intro u hu
  obtain ⟨Q,m,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨q,ge,_⟩ := Finset.mem_filter.mp m
  refine Finset.mem_product.mpr ⟨leaves_sub hx q,increment_mem hx pr hp hs m
    (by linarith [R.threshold]) ?_⟩
  intro notroot
  let V := vertices r j p X
  let B := parent V p Q
  have adj : edge V p Q B := (parent_step m notroot).1
  obtain ⟨b,hb,_⟩ := Finset.mem_filter.mp adj.2.1
  apply comparable_sides (B := B) hx ⟨b,hb⟩ q
  have f := edge_distance adj
  rw [offset,add_comm (ctr p Q),sub_add_cancel] at f
  obtain ⟨k,hk⟩ : ∃ k, liftAt p (ctr p B) (ctr p Q) = ctr p Q - p.shift k := ⟨_,rfl⟩
  have a := p.sep_le (ctr p Q) (ctr p B) (-k)
  rw [p.shift_neg,← sub_eq_add_neg,sub_right_comm,← hk] at a
  refine a.trans (f.trans ?_)
  exact le_mul_of_one_le_left (add_nonneg (width_pos _ _).le (width_pos _ _).le) (by norm_num)

private lemma dots_bound (R : Ready r j) (hx : r.admissible j p X) (hp : 0 < prec r.a) :
    dots r j p X ⊆ envelope r j p X ×ˢ grid r.a := by
  intro z hz
  obtain ⟨Q,m,t⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨l,s⟩ := Finset.mem_filter.mp m
  obtain ⟨⟨v,x⟩,hv,rfl⟩ := Finset.mem_image.mp t
  exact Finset.mem_product.mpr ⟨leaves_sub hx l,(small_grid R hx hp s hv).1⟩

def layoutCost (a : Params) : ℝ :=
  4+527^2*(3+(grid a).card+(predGrid a).card : ℝ)

theorem layout_capacity {α : Type} {F : α → Cloud} (R : Ready r j)
    (adm : ∀ x, r.admissible j p (F x)) (pred : ∀ x, Predictions r j p (F x))
    (hp : 0 < prec r.a) (hs : prec r.a ≤ 1/1000) (γ : ℝ) :
    Capacity (fun x => layout r j p (F x)) fun x =>
      1 + layoutCost r.a * (encode r γ j p (F x)).occupied p (r.a.M j) := by
  let N := fun x => ((encode r γ j p (F x)).occupied p (r.a.M j) : ℝ)
  apply ((tree_capacity adm γ).conditional (g := fun x => layout r j p (F x))
    (d := fun x => (layoutCost r.a-4)*N x) ?_).weaken (fun _ _ e => e)
    (fun x => by change 1+4*N x + _ ≤ 1+layoutCost r.a*N x; linarith)
  intro z
  let S := {x // treeData r j p (F x) = treeData r j p (F z)}
  let E := envelope r j p (F z)
  have env (x : S) : envelope r j p (F x.val) = E := by
    unfold E envelope envRadius
    rw [x.property]
  have l (x : S) : leaves r.a (r.a.M j) p (fixed r j p (F x.val)) ⊆ E :=
    (leaves_sub (adm x.val)).trans (env x).subset
  have v (x : S) : vertices r j p (F x.val) ⊆ E := (Finset.filter_subset _ _).trans (l x)
  have o (x : S) : occupied r j p (F x.val) ⊆ E := (Finset.filter_subset _ _).trans (l x)
  have d (x : S) : dots r j p (F x.val) ⊆ E ×ˢ grid r.a := by
    rw [← env x]; exact dots_bound R (adm _) hp
  have s (x : S) : steps r j p (F x.val) ⊆ E ×ˢ predGrid r.a := by
    rw [← env x]; exact step_bound R (adm _) (pred _) hp hs
  refine ((Capacity.subsets _ _ l).pair ((Capacity.subsets _ _ v).pair
    ((Capacity.subsets _ _ o).pair ((Capacity.subsets _ _ d).pair
      (Capacity.subsets _ _ s))))).weaken ?_ ?_
  · intro x y eq
    simp only [Prod.mk.injEq] at eq
    obtain ⟨a,b,c,d',e⟩ := eq
    exact Prod.ext (x.property.trans y.property.symm) (Prod.ext a (Prod.ext b
      (Prod.ext c (Prod.ext d' (funext (steps_decode b e))))))
  intro x
  have bound : (E.card:ℝ) ≤ 527^2*N x.val := by
    rw [← env x]
    unfold N
    exact_mod_cast envelope_bound r j p (F x.val) γ
  simp only [Finset.card_product,Nat.cast_mul]
  unfold layoutCost
  linarith only [mul_le_mul_of_nonneg_right bound
    (by positivity : (0:ℝ) ≤ 3+(grid r.a).card+(predGrid r.a).card)]

end Orient.Rec.Fibre
