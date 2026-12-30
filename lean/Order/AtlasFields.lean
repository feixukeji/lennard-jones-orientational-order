import Order.Adjacent
import Order.PatchTree
import Order.MeasureField
import Orient.Rec.Prediction

/-! Construct the whole forest before rounding any of the predictions.
The labels are unchanged by rounding, including at a nonroot leaf far
from the origin in the developed coordinates. -/
noncomputable section
open LJ LJ.Local Set Metric Filter
open scoped Classical
namespace Orient.Concrete.Code

private lemma round_field {a : Params} {u : ℝ} (hp : 0 < prec a) (hs : prec a ≤ 1)
    (hu : 0 < u) (b : Plane) (θ : ℝ) :
    ∃ d : Lattice × ℤ, (‖b‖ ≤ 0.62 → ‖predict a u d 0‖ ≤ 2+10*prec a*u) ∧
      |(d.2:ℝ)*prec a| ≤ 7 ∧ ∀ x : Plane, ‖x‖ ≤ 6*u →
        dist (b+rotP θ x) (predict a u d x) ≤ 8*prec a*u := by
  obtain ⟨i,hi,hr⟩ := angle_grid hp hs θ
  let h := prec a*u
  let z := round h b
  let P : Plane := h • !₂[(z.1:ℝ),(z.2:ℝ)]
  have ht : ‖b-P‖ ≤ 2*h := transl_grid (mul_pos hp hu) b
  refine ⟨(z,i),?_,hi,fun x hx => ?_⟩
  · intro hb
    simp only [predict,map_zero,add_zero]
    change ‖P‖ ≤ _
    have y := norm_sub_le b (b-P)
    rw [sub_sub_cancel] at y
    unfold h at ht
    linarith [mul_pos hp hu]
  refine (dist_add_add_le b _ P _).trans ?_
  rw [dist_eq_norm b P]
  have k := (hr x).trans (mul_le_mul_of_nonneg_left hx hp.le)
  unfold h at ht
  linarith

variable {r : Run} {j : ℕ} {p : Period} {X : Cloud} {Q : Cell}

private lemma vertex_regular (m : Q ∈ vertices r j p X) :
    Regular r j p X Q ∧ (localSet p Q (support p X)).Nonempty := by
  obtain ⟨a,b,c⟩ := Finset.mem_filter.mp m
  exact ⟨⟨a,b⟩,c⟩

private lemma radius_large (h : r.a.Valid) (m : Q ∈ vertices r j p X) :
    20 ≤ 6*side (r.a.M j) Q := by
  have g := (vertex_regular m).1.2
  unfold threshold at g
  linarith [h.2.2.2.2.2.2.2.2.2.1]

private lemma leaf_safe (hx : r.admissible j p X) (m : Q ∈ vertices r j p X) :
    Rigid.Safe (r.a.tol j) (rescale (p.lift (points X)) (spacing_pos hx)).val
      ((r.spacing j)⁻¹ • ctr p Q) (6*side (r.a.M j) Q) := by
  have reg := (vertex_regular m).1
  have st := (Finset.mem_filter.mp reg.1).2.1.resolve_left reg.2.not_gt
  let l := r.spacing j
  have hl : 0 < l := spacing_pos hx
  rintro _ ⟨⟨x,hm,rfl⟩,hd⟩
  rw [mem_closedBall,dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hl),inv_mul_le_iff₀ hl] at hd
  refine rescale_good hl (regular_good hx st hm ?_)
  rw [show 24*p.L/2^Q.1 = 24*(p.L/2^Q.1) by ring,← side_eq hx.1 Q]
  unfold l at hd
  linarith

private lemma inner_site (hx : r.admissible j p X) (Q : Cell) {x : Plane}
    (hm : x ∈ support p X) (h : dist ((r.spacing j)⁻¹ • x) ((r.spacing j)⁻¹ • ctr p Q) ≤
      3*(6*side (r.a.M j) Q)/8) : x ∈ localSet p Q (support p X) := by
  have hl := spacing_pos hx
  rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hl),inv_mul_le_iff₀ hl] at h
  refine ⟨hm,(gauge_bound p _).trans ?_⟩
  rw [show 3*p.L/2^Q.1 = 3*(p.L/2^Q.1) by ring,← side_eq hx.1 Q]
  linarith

private lemma outer_site (hx : r.admissible j p X) {x : Plane}
    (h : x ∈ localSet p Q (support p X)) :
    dist ((r.spacing j)⁻¹ • x) ((r.spacing j)⁻¹ • ctr p Q) ≤ 6*side (r.a.M j) Q := by
  rw [dist_eq_norm,← smul_sub]
  exact local_dist hx h

private def label (l : ℝ) (g : Plane → Rigid.Patch) (x : Plane) := (g (l⁻¹ • x)).label

private lemma field_chart (hx : r.admissible j p X)
    (hp : 0 < prec r.a) (hs : prec r.a ≤ 1)
    (h₀ : 0 ≤ r.a.tol j) (hq : r.a.tol j ≤ 1/10^24)
    (small : 10^10 * Real.sqrt (r.a.tol j) ≤ prec r.a / 3)
    (m : Q ∈ vertices r j p X) (hu : 20 ≤ 6*side (r.a.M j) Q)
    {g : Plane → Rigid.Patch}
    (hg : Rigid.Field (r.a.tol j) (rescale (p.lift (points X)) (spacing_pos hx)).val
      ((r.spacing j)⁻¹ • ctr p Q) (6*side (r.a.M j) Q) g) :
    ∃ d, predicts r j p Q (support p X) d (label (r.spacing j) g) ∧
      ((g ((r.spacing j)⁻¹ • ctr p Q)).label = 0 →
        ‖predict r.a (side (r.a.M j) Q) d 0‖ ≤ 2+10*prec r.a*side (r.a.M j) Q) := by
  let u := side (r.a.M j) Q
  let l := r.spacing j
  let c := ctr p Q
  have hl : 0 < l := spacing_pos hx
  have up : 0 < u := by unfold u; linarith
  let S := rescale (p.lift (points X)) hl
  have mem (x) (h : x ∈ localSet p Q (support p X)) :
      l⁻¹ • x ∈ S.val ∩ closedBall (l⁻¹ • c) (6*u) :=
    ⟨⟨x,h.1,rfl⟩,mem_closedBall.mpr (outer_site hx h)⟩
  obtain ⟨θ,inj,est,edges,ori,zero⟩ := Rigid.field_geometry h₀ hq
    (by linarith : 10 ≤ 6*side (r.a.M j) Q) (leaf_safe hx m) hg
  let b := (g (l⁻¹ • c)).val (l⁻¹ • c)
  obtain ⟨d,hd,ht,he⟩ := round_field hp hs up b θ
  refine ⟨d,⟨?_,ht,?_,?_,?_⟩,fun e => hd (zero e)⟩
  · intro x h y k e
    exact (smul_right_inj (inv_ne_zero hl.ne')).mp (inj (mem x h) (mem y k) e)
  · intro x h
    have bnd := est _ (mem x h)
    change ‖triPoint 1 (label l g x) - (b+rotP θ (l⁻¹ • x-l⁻¹ • c))‖ ≤
      10^10 * Real.sqrt (r.a.tol j) * (6*u) at bnd
    rw [← smul_sub,← dist_eq_norm] at bnd
    rw [← dist_eq_norm]
    refine (dist_triangle _ (b+rotP θ (l⁻¹ • (x-c))) _).trans ?_
    exact (add_le_add bnd (he _ (local_dist hx h))).trans
      (by change _ ≤ 10*prec r.a*u; linarith [mul_le_mul_of_nonneg_right small up.le])
  · intro x h y k
    exact (rescale_near hl).symm.trans (edges _ (mem x h) _ (mem y k))
  intro x h y k z m hxy hxz hyz hp
  apply ori _ (mem x h) _ (mem y k) _ (mem z m) ((rescale_near hl).mpr hxy)
    ((rescale_near hl).mpr hxz) ((rescale_near hl).mpr hyz)
  rw [← smul_sub,← smul_sub]
  exact rescale_cross hl hp

set_option maxHeartbeats 1000000 in
theorem compatible_atlas (hv : r.a.Valid) (hx : r.admissible j p X)
    (hp : 0 < prec r.a) (hs : prec r.a ≤ 1)
    (h₀ : 0 ≤ r.a.tol j) (hq : r.a.tol j ≤ 1/10^24)
    (small : 10^10 * Real.sqrt (r.a.tol j) ≤ prec r.a / 3) :
    ∃ f, fits r j p X f := by
  let V := vertices r j p X
  let l := r.spacing j
  have hl : 0 < l := spacing_pos hx
  let S := (rescale (p.lift (points X)) hl).val
  let c := fun Q => l⁻¹ • ctr p Q
  let u := fun Q => 6*side (r.a.M j) Q
  let P := fun Q => Rigid.Field (r.a.tol j) S (c Q) (u Q)
  let R := fun Q (g : Plane → Rigid.Patch) => (g (c Q)).label = 0
  let L := fun Q f B g => (overlap p (support p X) Q B).Nonempty ∧
    ∀ x ∈ overlap p (support p X) Q B, label l f x = label l g (x+offset p Q B)
  let : Inhabited Rigid.Patch := ⟨⟨0,0,0⟩⟩
  have bound : r.a.tol j ≤ 1/10000 := by linarith
  have base (Q) (h : Q ∈ V) : ∃ f, P Q f ∧ R Q f := by
    obtain ⟨x,hx'⟩ := (vertex_regular h).2
    exact Rigid.field_root h₀ bound (by linarith [radius_large hv h] : 10 ≤ u Q)
      (leaf_safe hx h) ⟨_,⟨x,hx'.1,rfl⟩,mem_closedBall.mpr (outer_site hx hx')⟩
  have step (Q B) (e : edge V p Q B) (g) (hg : P B g) : ∃ f, P Q f ∧ L Q f B g := by
    let t := l⁻¹ • offset p Q B
    have per := rescale_period (p := p) Q B X hl
    have hd : dist (c Q+t) (c B) ≤ (u Q+u B)/6 := by
      unfold c t u
      rw [dist_eq_norm,← smul_add,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos
        (inv_pos.mpr hl),inv_mul_le_iff₀ hl]
      unfold l
      linarith [edge_distance e,side_eq hx.1 Q,side_eq hx.1 B]
    obtain ⟨f,hf,⟨y,hy,a,b⟩,agree⟩ := Rigid.field_child h₀ bound (radius_large hv e.1)
      (radius_large hv e.2.1) (leaf_safe hx e.1) per hd hg
    refine ⟨f,hf,?_,?_⟩
    · obtain ⟨x,hx',rfl⟩ := hy
      have h : l⁻¹ • (x+offset p Q B) ∈ S := by rw [smul_add]; exact (per _).mp ⟨x,hx',rfl⟩
      obtain ⟨v,hv',e'⟩ := h
      have id := (smul_right_inj (inv_ne_zero hl.ne')).mp e'
      rw [id] at hv'
      exact ⟨x,inner_site hx Q hx' a,inner_site hx B hv' (by rw [smul_add]; exact b)⟩
    · intro x h
      unfold label
      rw [smul_add]
      exact agree _ ⟨x,h.1.1,rfl⟩ (outer_site hx h.1)
        (by rw [← smul_add]; exact outer_site hx h.2)
  obtain ⟨g,hg⟩ := tree_extend (V := V) (p := p) P R L base step
  have chooseD (Q) : ∃ d, Q ∈ V → predicts r j p Q (support p X) d (label l (g Q)) ∧
      (Q = root V p Q → ‖predict r.a (side (r.a.M j) Q) d 0‖ ≤
        2+10*prec r.a*side (r.a.M j) Q) := by
    by_cases h : Q ∈ V
    · obtain ⟨d,m,a⟩ := field_chart hx hp hs h₀ hq small h (radius_large hv h) (hg Q h).1
      exact ⟨d,fun _ => ⟨m,fun he => a ((hg Q h).2.1 he)⟩⟩
    exact ⟨0,fun v => (h v).elim⟩
  choose d hd using chooseD
  exact ⟨fun Q => (d Q,label l (g Q)),fun Q h hn => (hg Q h).2.2 hn,hd⟩

def Predictions (r : Run) (j : ℕ) (p : Period) (X : Cloud) :=
  fits r j p X (charts r j p X)

lemma prediction_ok (h : Predictions r j p X) (reg : Regular r j p X Q)
    (ne : (localSet p Q (support p X)).Nonempty) :
    predicts r j p Q (support p X) (prediction r j p Q X) (atlas r j p Q X) :=
  (h.2 Q (Finset.mem_filter.mpr ⟨reg.1,reg.2,ne⟩)).1

theorem predictions (w : Window) :
    ∀ᶠ a in table w, a.Valid → ∀ r : Run, r.a = a → ∀ j p X,
      r.admissible j p X → Predictions r j p X := by
  filter_upwards [fine_enough w (by norm_num : (0:ℝ) < 1/10^24)
    (by norm_num : (0:ℝ) < 10^10)] with a h
  intro hv r hr j p X hx
  subst a
  obtain ⟨hp,hs,_,h⟩ := h
  obtain ⟨lo,hi,b⟩ := h j
  exact charts_fit (compatible_atlas hv hx hp (by linarith) lo.le hi b)

end Orient.Concrete.Code
