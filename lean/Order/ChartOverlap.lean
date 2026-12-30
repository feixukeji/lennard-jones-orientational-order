import Order.LeafMatches
import Order.ConnectedMargin
import Order.ChartMoves

/-! Work in the physical lifts centred on the first cell. The same
isometry works throughout the overlap, with a margin of one leaf width
to the chart boundary. -/
noncomputable section
open LJ LJ.Local Set Metric
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {r : Run} {j : ℕ} {p : Period} {X : Cloud} {Q B : Cell} {x y : Plane}

def inner (p : Period) (Q : Cell) (x : Plane) := gauge p (x-ctr p Q) ≤ 2*width p Q

def bandPair (p : Period) (X : Cloud) (Q B : Cell) :=
  {x ∈ support p X | inner p Q x ∧ inner p B (x+offset p Q B)}

lemma inner_local (h : inner p Q x) (m : x ∈ support p X) :
    x ∈ localSet p Q (support p X) := by
  refine ⟨m,?_⟩
  rw [mul_div_assoc]
  unfold inner width at h
  have t := width_pos p Q
  unfold width at t; linarith

lemma offset_period (p : Period) (Q B : Cell) : ∃ w, offset p Q B = p.shift w := by
  obtain ⟨w,e⟩ : ∃ w, liftAt p (ctr p B) (ctr p Q) = ctr p Q - p.shift w := ⟨_,rfl⟩
  exact ⟨-w,by rw [offset,e,sub_sub_cancel_left,p.shift_neg]⟩

lemma plus_period (m : x ∈ support p X) (Q B : Cell) :
    x + offset p Q B ∈ support p X := by
  obtain ⟨w,e⟩ := offset_period p Q B
  rw [e,← neg_neg w,p.shift_neg,← sub_eq_add_neg]
  exact shifted_support m _

lemma bandPair.sub (h : x ∈ bandPair p X Q B) : x ∈ Code.overlap p (support p X) Q B :=
  ⟨inner_local h.2.1 h.1,inner_local h.2.2 (plus_period h.1 Q B)⟩

lemma segment_gauge {z : Plane} {u : ℝ} (a : gauge p (x-z) ≤ u)
    (b : gauge p (y-z) ≤ u) {w : Plane} (m : w ∈ segment ℝ x y) :
    gauge p (w-z) ≤ u := by
  obtain ⟨s,t,hs,ht,k,rfl⟩ := m
  rw [show s • x + t • y - z = s • (x-z) + t • (y-z) by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,k,one_smul]]
  refine (gauge_add _ _ _).trans ?_
  rw [gauge_smul p hs,gauge_smul p ht]
  exact (add_le_add (mul_le_mul_of_nonneg_left a hs)
    (mul_le_mul_of_nonneg_left b ht)).trans_eq (by rw [← add_mul,k,one_mul])

lemma inner_buffer (hx : r.admissible j p X) (R : Ready r j)
    (m : Q ∈ vertices r j p X) (a : inner p Q x) {y}
    (b : y ∈ support p X) (d : dist y x ≤ 4*r.spacing j) :
    y ∈ localSet p Q (support p X) := by
  have h := mul_le_mul_of_nonneg_right (R.threshold.trans (vertex_reg m).2) (spacing_pos hx).le
  rw [side_eq hx.1] at h
  have e := (gauge_add p (y-x) (x-ctr p Q)).trans (add_le_add (gauge_bound _ _) a)
  rw [sub_add_sub_cancel] at e
  rw [dist_eq_norm] at d
  refine ⟨b,?_⟩
  rw [mul_div_assoc]
  unfold width at e
  linarith [spacing_pos hx]

lemma overlap_buffer (hx : r.admissible j p X) (R : Ready r j)
    (q : Q ∈ vertices r j p X) (b : B ∈ vertices r j p X)
    (a : x ∈ bandPair p X Q B) (c : y ∈ bandPair p X Q B)
    {w : Plane} (m : w ∈ segment ℝ x y) {z : Plane}
    (hz : z ∈ support p X) (d : dist z w ≤ 4*r.spacing j) :
    z ∈ Code.overlap p (support p X) Q B := by
  refine ⟨inner_buffer hx R q (segment_gauge a.2.1 c.2.1 m) hz d,
    inner_buffer hx R b ?_ (plus_period hz Q B) (by rwa [dist_add_right])⟩
  have e := a.2.2
  have f := c.2.2
  unfold inner at e f ⊢
  rw [← sub_sub_eq_add_sub] at e f ⊢
  exact segment_gauge e f m

lemma overlap_slices (R : Ready r j) (hx : r.admissible j p X)
    (pr : Predictions r j p X) (q : Q ∈ vertices r j p X) (b : B ∈ vertices r j p X) :
    let S := support p X
    let D := Code.overlap p S Q B
    Slice S D (r.spacing j) (r.a.tol j) (Code.atlas r j p Q X) ∧
    Slice S D (r.spacing j) (r.a.tol j) (fun x => Code.atlas r j p B X (x+offset p Q B)) := by
  intro S D
  obtain ⟨x,m⟩ := (Finset.mem_filter.mp q).2.2
  obtain ⟨y,n⟩ := (Finset.mem_filter.mp b).2.2
  have a := leaf_slice R hx pr (vertex_reg q) m
  have t := leaf_slice R hx pr (vertex_reg b) n
  refine ⟨⟨a.pos,a.small,fun x h => a.good _ h.1,fun _ u _ v => a.inj u.1 v.1,
    fun _ u _ v => a.edges _ u.1 _ v.1,fun _ u _ v _ z => a.ori _ u.1 _ v.1 _ z.1⟩,
    a.pos,a.small,fun _ h => a.good _ h.1,
    fun _ u _ v e => add_right_cancel (t.inj u.2 v.2 e),?_,?_⟩
  · intro x u y v
    rw [← t.edges _ u.2 _ v.2]
    simp only [near,ne_eq,add_left_inj,add_sub_add_right_eq_sub]
  intro x u y v z w xy xz yz h
  apply t.ori _ u.2 _ v.2 _ w.2
  · simpa [near] using xy
  · simpa [near] using xz
  · simpa [near] using yz
  · simpa using h

def transition (r : Run) (j : ℕ) (p : Period) (X : Cloud) (Q B : Cell) (t : Move) :=
  ∀ x ∈ bandPair p X Q B, Code.atlas r j p B X (x+offset p Q B) =
    act t (Code.atlas r j p Q X x)

theorem transition_exists (R : Ready r j) (hx : r.admissible j p X)
    (pr : Predictions r j p X) (q : Q ∈ vertices r j p X) (b : B ∈ vertices r j p X) :
    ∃ t, transition r j p X Q B t := by
  by_cases ne : (bandPair p X Q B).Nonempty
  swap
  · exact ⟨0,fun x h => (ne ⟨x,h⟩).elim⟩
  obtain ⟨x,m⟩ := ne
  obtain ⟨a,c⟩ := overlap_slices R hx pr q b
  have inside : InteriorSite (support p X) (Code.overlap p (support p X) Q B) (r.spacing j) x := by
    refine ⟨bandPair.sub m,fun y hy d => overlap_buffer hx R q b m m (left_mem_segment ..) hy ?_⟩
    rw [dist_eq_norm]
    linarith [d.2,spacing_pos hx]
  obtain ⟨k,w,t⟩ := chart_transition a c inside
  refine ⟨(k,w),fun y my => t y ?_⟩
  exact connected_margin a (R.frozen hx 0).lo (bandPair.sub m) (bandPair.sub my)
    fun _ l _ h d => overlap_buffer hx R q b m my l h d

end Orient.Rec.Fibre
