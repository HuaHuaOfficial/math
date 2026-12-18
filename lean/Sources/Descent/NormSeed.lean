import ReceiverNormTower

/-! RR28a. Primitive integral bidirectional equations in the q-series
ring itself, including the bad prime two.  In characteristic two the
forward component is simple: any extra copy would force transverse
degree at least four, whereas the true two-neighbour product has three. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace DotsCurve.Center.Receiver.CM.QSeries.Quay
open Polynomial Polynomial.Bivariate Spoke Sheet Wheel Wheel.ChartRatio
open scoped Classical
local notation "k" => ZMod 2
local notation "S" => PowerSeries (ZMod 2)
local notation "I" => PowerSeries ℤ
local notation "BP" => Polynomial (Polynomial (ZMod 2))
variable {r n d : ℕ}

structure Node (r : ℕ) (H : BP) : Prop where
  prime : Nat.Prime r
  nz : H ≠ 0
  lon : H.natDegree ≤ r+1
  lat : (swap H).natDegree ≤ r+1
  up : Spoke.pair (col r) reducedJ H = 0
  down : Spoke.pair reducedJ (col r) H = 0

theorem Node.good {H : BP} (e : Node r H) (ho : Odd r) : Equation r H :=
  ⟨e.prime,ho,e.nz,e.lon,e.lat,e.up,e.down⟩

theorem root [Fact r.Prime] (hr : r.Prime) :
    ∃ b : Grid (r+1) ℤ,
      Node r (sheet (fun j i => (b j i : k))) ∧ layers inverseJ (dil r) b := by
  obtain ⟨H,h0,h1,h2,h⟩ := Wheel.equation r
  let a := grid (r+1) H
  have ha : sheet a=H := sheet_grid h1 h2
  have hc : layers inverseJ (dil r) a := by
    constructor
    · rw [layer_equiv,ha]
      exact (Wheel.transfer r H).mpr (fun z hz => (h z hz.1 hz.2).1)
    rw [layer_equiv,ha]
    exact (Wheel.dual r H).mpr (fun z hz => (h z hz.1 hz.2).2)
  have he : ∃ j i, a j i≠0 := by
    by_contra! he
    apply h0
    rw [←ha]
    simp [sheet,row,he]
  obtain ⟨j,i,hji⟩ := he
  obtain ⟨b,hb,l,n,hln⟩ := Sheet.primitive hc hji
  refine ⟨b,⟨hr,?_,sheet_deg _,sheet_lat _,?_,?_⟩,hb⟩
  · intro hh
    have hv := congrArg (fun a : Grid (r+1) k => a l n)
      (grid_sheet (fun j i => (b j i:k)))
    rw [hh] at hv
    apply hln
    exact hv.symm.trans (by simp [grid])
  · have hz := (layer_equiv _ _ _).mp (morph hb.2 (algebraMap ℤ k))
    rw [dil,PowerSeries.map_expand] at hz
    rw [col,dite_eq_left hr.ne_zero]
    exact hz
  · have hz := (layer_equiv _ _ _).mp (morph hb.1 (algebraMap ℤ k))
    rw [dil,PowerSeries.map_expand] at hz
    rw [col,dite_eq_left hr.ne_zero]
    exact hz

theorem square (f : S) : PowerSeries.expand 2 (by decide) f=f^2 := by
  simpa only [ZMod.card] using FiniteField.PowerSeries.expand_card f

theorem tiny {H : BP} (h : Spoke.pair reducedJ (col 2) H=0) :
    (X-C ((X:k[X])^2)) ∣ H := by
  have hc : col 2=reducedJ^2 := by rw [col,dite_eq_left (by decide : 2≠0),square]
  apply dvd_iff_isRoot.mpr
  apply spec_j
  change spec reducedJ (eval ((X:k[X])^2) H)=spec reducedJ 0
  rw [map_zero]
  have he : Spoke.pair reducedJ (col 2) = (spec reducedJ).comp (evalRingHom ((X:k[X])^2)) := by
    apply Polynomial.ringHom_ext'
    · apply DFunLike.ext
      intro a
      simp only [RingHom.comp_apply,pair_C,coe_evalRingHom,eval_C]
    rw [pair_X,hc,RingHom.comp_apply,coe_evalRingHom,eval_X,map_pow,spec_X]
  rw [he] at h
  exact h

theorem simple {H : BP} (h : Node 2 H) :
    ∃ G : BP, H = (X-C ((X:k[X])^2))*G ∧ Spoke.pair reducedJ (col 2) G≠0 := by
  obtain ⟨G,hg⟩ := tiny h.down
  refine ⟨G,hg,?_⟩
  intro he
  obtain ⟨V,hv⟩ := tiny he
  have hn : swap H≠0 := fun hz => h.nz (swap.injective (hz.trans (map_zero _).symm))
  have ht := h.lat
  have hz : swap (X-C ((X:k[X])^2))=C (X:k[X])-(X:BP)^2 := by
    rw [map_sub,swap_Y,swap_C,Polynomial.map_pow,map_X]
  rw [hg,hv,map_mul,map_mul,hz] at hn ht
  have hp : (C (X:k[X])-(X:BP)^2).natDegree=2 := by
    rw [natDegree_sub_eq_right_of_natDegree_lt (by rw [natDegree_C,natDegree_X_pow];decide),
      natDegree_X_pow]
  have hq := left_ne_zero_of_mul hn
  have ht' := right_ne_zero_of_mul hn
  rw [natDegree_mul hq ht',natDegree_mul hq (right_ne_zero_of_mul ht'),hp] at ht
  omega

def axis (n : ℕ) : I :=
  if hn : n≠0 then PowerSeries.expand n hn inverseJ else 0

theorem axis_exp (hn : n≠0) (hd : d≠0) :
    PowerSeries.expand n hn (axis d)=axis (n*d) := by
  rw [axis,dite_eq_left hd,axis,dite_eq_left (mul_ne_zero hn hd),PowerSeries.expand_mul]

theorem axis_one : axis 1=inverseJ := by
  rw [axis,dite_eq_left one_ne_zero,PowerSeries.expand_one_apply]

def ink : I →+* S := PowerSeries.map (algebraMap ℤ k)
theorem axis_ink (hd : d≠0) : ink (axis d)=col d := by
  rw [axis,dite_eq_left hd,ink,PowerSeries.map_expand,col,dite_eq_left hd]
  rfl

theorem axis_ne (hn : n≠0) (hd : d≠0) (h : n ≠ d) : axis n≠axis d := by
  intro he
  have hh := congrArg ink he
  rw [axis_ink hn,axis_ink hd] at hh
  apply h
  exact_mod_cast ((ord_col hn).symm.trans ((congrArg PowerSeries.order hh).trans (ord_col hd)))

def applyAt {R : Type} [CommRing R] (x y : R) :=
  eval₂RingHom (eval₂RingHom (Int.castRingHom R) x) y

theorem apply_natural {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (x y : A) : f.comp (applyAt x y) = applyAt (f x) (f y) := by
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    simp only [RingHom.comp_apply,applyAt,coe_eval₂RingHom,eval₂_C,eval₂_X]
  simp only [RingHom.comp_apply,applyAt,coe_eval₂RingHom,eval₂_X]

theorem of_layer {x y : I} {b : Grid d ℤ} (h : Sheet.layer x y b) :
    applyAt x y (sheet b)=0 := by
  have ho : algebraMap ℤ ℤ=RingHom.id ℤ := Subsingleton.elim _ _
  have hi := (layer_equiv _ _ _).mp h
  rw [ho,PowerSeries.map_id] at hi
  unfold applyAt
  rw [show Int.castRingHom I=PowerSeries.C from Subsingleton.elim _ _]
  exact hi

theorem shifted {x y : I} {b : Grid d ℤ} (hn : n≠0) (h : Sheet.layer x y b) :
    applyAt (PowerSeries.expand n hn x) (PowerSeries.expand n hn y) (sheet b)=0 := by
  change applyAt ((PowerSeries.expand n hn).toRingHom x)
    ((PowerSeries.expand n hn).toRingHom y) _=0
  rw [←apply_natural,RingHom.comp_apply,of_layer h,map_zero]

theorem stride (hr : r.Prime) (hd : d≠0) :
    ∃ b : Grid (r+1) ℤ, Node r (sheet (fun j i => (b j i:k))) ∧
      applyAt (axis d) (axis (d*r)) (sheet b)=0 ∧
      applyAt (axis (d*r)) (axis d) (sheet b)=0 := by
  letI : Fact r.Prime := ⟨hr⟩
  obtain ⟨b,e,h,h'⟩ := root hr
  have hu := shifted hd h
  have hv := shifted hd h'
  have hz : PowerSeries.expand d hd (dil r) = axis (d*r) := by
    rw [axis,dite_eq_left (mul_ne_zero hd hr.ne_zero),PowerSeries.expand_mul]
    rfl
  rw [hz] at hu hv
  rw [axis,dite_eq_left hd]
  exact ⟨b,e,hu,hv⟩

#print axioms root
#print axioms simple
#print axioms stride
end DotsCurve.Center.Receiver.CM.QSeries.Quay
