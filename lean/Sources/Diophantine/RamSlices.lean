import DotsRamTurn

/-! Recover 1/j from Δ(parent)/Δ(child), with the correct orientation.
No CM division polynomial or horizontality hypothesis on the slice. -/
set_option maxHeartbeats 1000000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate.DyadicMarker
open scoped Classical nonZeroDivisors
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
open AstraQuadraticOrder Ideal IsUltrametricDist
local notation "K₂" => ℂ_[2]
variable {A : Type} [CommRing A] {p N : ℕ} {f : Form p N}
  (o : Oriented A f) {L : AddSubgroup A}

open Return Velu PeriodPair

variable {o} {Y c:A} {φ:A→+ℤ_[2]}

private theorem dichotomy (h:Regular o L φ Y c) (n:ℕ) (x:A) :
    x∈cut L φ n ↔ x∈cut L φ (n+1) ∨ x-2^n*c∈cut L φ (n+1) := by
  obtain ⟨j,hj⟩ := h.lift (n+1)
  have h1 := (h.gen.shift j).cut_at h.unit hj
  have h0 := (h.gen.shift j).cut_at h.unit (dvd_trans
    (pow_dvd_pow _ (Nat.le_succ n)) hj)
  rw [h0,h1,h1]
  constructor
  · rintro ⟨a,b,rfl⟩
    by_cases h : 2∣b
    · obtain ⟨k,rfl⟩ := h
      left;refine ⟨a,k,?_⟩;push_cast;ring
    have : 2∣b-1 := by omega
    obtain ⟨k,hk⟩ := this
    right;refine ⟨a,k,?_⟩
    rw [show b=2*k+1 by omega]
    push_cast;ring
  rintro (⟨a,b,rfl⟩|⟨a,b,hb⟩)
  · refine ⟨a,2*b,?_⟩;push_cast;ring
  rw [sub_eq_iff_eq_add.mp hb]
  refine ⟨a,2*b+1,?_⟩;push_cast;ring

private theorem detector {R M:PeriodPair} {a:ℂ} (h:WP.Cover R M 1 a)
    (hr:Delta R.lattice.toAddSubgroup≠0) (hm:Delta M.lattice.toAddSubgroup≠0) :
    let x:=Delta M.lattice.toAddSubgroup/Delta R.lattice.toAddSubgroup
    cusp R.lattice.toAddSubgroup=x/(x+16)^3 := by
  obtain ⟨b,m⟩ := WP.extend h.na h.ta
  have he := (WD.transfer h m hr hm).2
  have hz : WP.x R a b a=0 := by simp [WP.x]
  rw [hz] at he
  dsimp only
  rw [presented m hr,he]
  let y := WP.lam R a b
  have hy : y≠0 := m.nz
  change (16*y^2*(1-y)^2)/(16*(1-y+y^2))^3 =
    WD.kappa 0 y/(WD.kappa 0 y+16)^3
  have h1 : WD.kappa 0 y = 16*(1-y)^2/y := by
    simp only [WD.kappa,WD.A,WD.B,mul_zero,zero_pow (by decide : 2≠0),sub_zero,zero_add]
    ring
  have h2 : WD.kappa 0 y+16 = 16*(1-y+y^2)/y := by
    rw [h1];field_simp;ring
  rw [h2,h1]
  by_cases hd : 1-y+y^2=0
  · simp [hd]
  field_simp

theorem Regular.detect (h:Regular o L φ Y c) (n:ℕ) :
    let x:=Jcut o L φ n
    cusp ((cut L φ (n+1)).map o.i.toAddMonoidHom)=x/(x+16)^3 := by
  obtain ⟨j,hj⟩ := h.lift (n+1)
  let C := h.chart hj
  let B := h.chart (dvd_trans (pow_dvd_pow _ (Nat.le_succ n)) hj)
  let R := C.pair
  let M := B.pair
  let a := R.ω₂/2
  have ha : a=o.i (2^n*c) := by
    change (2^(n+1)*o.i c)/2=_
    rw [map_mul,map_pow,map_ofNat]
    ring
  have hr : R.lattice.toAddSubgroup=(cut L φ (n+1)).map o.i.toAddMonoidHom :=
    AddSubgroup.ext C.pair_mem
  have hm : M.lattice.toAddSubgroup=(cut L φ n).map o.i.toAddMonoidHom :=
    AddSubgroup.ext B.pair_mem
  have cover : WP.Cover R M 1 a := by
    refine ⟨one_ne_zero,R.ω₂_div_two_notMem_lattice,?_,?_⟩
    · unfold a;rw [add_halves];exact R.ω₂_mem_lattice
    intro z
    rw [one_mul]
    change z∈M.lattice.toAddSubgroup ↔ z∈R.lattice.toAddSubgroup ∨ z-a∈R.lattice.toAddSubgroup
    rw [hm,hr,ha]
    constructor
    · rintro ⟨x,hx,rfl⟩
      rcases (dichotomy h n x).mp hx with hx|hx
      · exact Or.inl ⟨x,hx,rfl⟩
      exact Or.inr ⟨_,hx,map_sub o.i _ _⟩
    rintro (⟨x,hx,rfl⟩|⟨x,hx,hz⟩)
    · exact ⟨x,(dichotomy h n x).mpr (.inl hx),rfl⟩
    have hx' : x+2^n*c∈cut L φ n :=
      (dichotomy h n _).mpr (.inr (by simpa using hx))
    refine ⟨_,hx',?_⟩
    change o.i x=z-o.i (2^n*c) at hz
    exact (map_add o.i _ _).trans (eq_sub_iff_add_eq.mp hz)
  have ht := detector cover (by rw [hr];exact h.nonzero _) (by rw [hm];exact h.nonzero _)
  rw [hr,hm] at ht
  exact ht

end DotsCurve.Center.Receiver.CM.Tate.DyadicMarker
#print axioms DotsCurve.Center.Receiver.CM.Tate.DyadicMarker.Regular.detect

end

/-! The first step uses *the same* normalized quadratic as all
subsequent ones. In particular the center is forced by the right
horizontal branch and is not an extra choice of a 2-adic unit. -/
set_option maxHeartbeats 1000000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate.DyadicMarker
open scoped Classical nonZeroDivisors
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
open AstraQuadraticOrder Ideal IsUltrametricDist
local notation "K₂" => ℂ_[2]
variable {A : Type} [CommRing A] {p N : ℕ} {f : Form p N}
  (o : Oriented A f) {L : AddSubgroup A}

open UpperHalfPlane

variable {o} {e:A→+*ℤ_[2]} {u:ℤ_[2]} {Y:A} {c:ℤ}

theorem FrameAt.up (h:FrameAt o (L:=L) e c Y) (hu:IsUnit u) :
    Regular o L (Cross o e u) (-(c:A)) Y := by
  obtain ⟨hc,hy,hb,_,hl,hr⟩ := h
  refine ⟨hb.flip,?_,?_,?_⟩
  · apply odd_unit
    change 2 ∣ diff o e u Y-1
    rw [even_iff,map_sub,map_one,sub_eq_zero,diff,map_sub,map_mul,hl,hr,red_one hu]
    decide
  · intro hz;rw [hz,Complex.zero_im] at hy;exact lt_irrefl _ hy
  rw [map_neg,map_intCast]
  simpa [Z] using (Z hc hy 0 0).coe_im_pos

theorem FrameAt.tripod (h:FrameAt o (L:=L) e c Y) (hu:IsUnit u) :
    Hop (2^12 * (Jcut o L (Right o e) 0)⁻¹) (Jcut o L (Cross o e u) 0) ∧
    (Jcut o L (Left e) 0/4096)*(Jcut o L (Cross o e u) 0/4096) = -(Jcut o L (Right o e) 0)⁻¹ := by
  have hv := h.up hu
  obtain ⟨hc,hy,hb,he,hl,hr⟩ := h
  have gr : IsUnit (Right o e c) := by
    apply odd_unit
    rw [even_iff,map_sub,map_one,sub_eq_zero]
    simpa [Right] using he
  have gl : IsUnit (Left e c) := by
    apply odd_unit
    rw [even_iff,map_sub,map_one,sub_eq_zero]
    exact he
  have fl : (2:ℤ_[2])^1 ∣ Left e Y := by rw [←red_zero];exact hl
  have fr : (2:ℤ_[2])^1 ∣ Right o e (Y+c) := by
    rw [←red_zero]
    change red 1 (e (o.twin (Y+c)))=0
    have hc' : red 1 (e (o.twin c))=1 := by simpa using he
    rw [map_add,map_add,map_add,hr,hc'];decide
  have fu : (2:ℤ_[2])^1 ∣ Cross o e u (-(c:A)) := by
    rw [←red_zero];exact diff_X o e c hu
  have Z₁ : Pair (cut L (Left e) 1) Y (↑(2*c:ℤ):A) := by
    simpa only [pow_one,Int.cast_mul,Int.cast_ofNat] using hb.cut_at gl fl
  have Z₂ : Pair (cut L (Right o e) 1) (Y+c) (↑(2*c:ℤ):A) := by
    have g : Pair L (Y+c) c := by simpa using hb.shift 1
    simpa only [pow_one,Int.cast_mul,Int.cast_ofNat] using g.cut_at gr fr
  have Z₃ : Pair (cut L (Cross o e u) 1) (2*Y) c := by
    have g := (hb.flip.cut_at hv.unit fu).flip
    simp only [pow_one] at g
    intro x
    rw [g]
    constructor
    · rintro ⟨r,s,rfl⟩;refine ⟨-r,-s,?_⟩;push_cast;ring
    rintro ⟨r,s,rfl⟩;refine ⟨-r,-s,?_⟩;push_cast;ring
  have hb' : 0<2*c := by omega
  have hw' : 0<(o.i (Y+c)).im := by simpa using hy
  have hw'' : 0<(o.i (2*Y)).im := by rw [map_mul,map_ofNat];simpa using hy
  let z := firstZ hb' hy
  let w := firstZ hb' hw'
  let t := firstZ hc hy
  let v := firstZ hc hw''
  have hne : (c:ℂ)≠0 := Int.cast_ne_zero.mpr hc.ne'
  have hw : (w:ℂ)=z+1/2 := by
    simp only [w,z,firstZ,map_add,map_intCast];push_cast;field_simp
  have ht : (t:ℂ)=2*z := by simp only [t,z,firstZ];push_cast;ring
  have hd : (v:ℂ)=2*t := by simp only [v,t,firstZ,map_mul,map_ofNat];ring
  have h0 : Dcut o L (Cross o e u) 0 = Delta (L.map o.i.toAddMonoidHom) := by
    rw [Dcut,cut_zero]
  have h0' : Dcut o L (Right o e) 0 = Delta (L.map o.i.toAddMonoidHom) := by
    rw [Dcut,cut_zero]
  have hz : Delta (L.map o.i.toAddMonoidHom) ≠0 := h0 ▸ hv.nonzero 0
  have hp : (2:ℂ)^24*Dcut o L (Right o e) 1*Dcut o L (Cross o e u) 1*
      Dcut o L (Left e) 1= -(Delta (L.map o.i.toAddMonoidHom)^3) := by
    unfold Dcut
    rw [at_basis o hb' hw' Z₂,at_basis o hc hw'' Z₃,at_basis o hb' hy Z₁,
      at_basis o hc hy hb]
    have he := disc hw ht hd
    push_cast;field_simp
    linear_combination he
  constructor
  · rw [Jcut,Jcut,h0',h0,inv_div,←mul_div_assoc]
    refine triangle (c:=Dcut o L (Left e) 1) (hv.nonzero 1) hz ?_ hp
    unfold Dcut
    rw [at_basis o hb' hw' Z₂,at_basis o hc hw'' Z₃,at_basis o hb' hy Z₁,
      at_basis o hc hy hb]
    have he := tri hw ht hd
    push_cast;field_simp
    linear_combination he
  have h0'' : Dcut o L (Left e) 0 = Delta (L.map o.i.toAddMonoidHom) := by
    rw [Dcut,cut_zero]
  have hn : Dcut o L (Left e) 1 ≠0 := by
    intro hn
    rw [hn,mul_zero] at hp
    exact (neg_ne_zero.mpr (pow_ne_zero 3 hz)) hp.symm
  have hn' := hv.nonzero 1
  simp only [Jcut,h0'',h0',h0,inv_div]
  field_simp
  linear_combination hp

theorem FrameAt.project (h:FrameAt o (L:=L) e c Y) (hu:IsUnit u) :
    Hop (2^12 * (Jcut o L (Right o e) 0)⁻¹) (Jcut o L (Cross o e u) 0) :=
  (h.tripod hu).1

variable (o)
def Seed (L:AddSubgroup A) (e:A→+*ℤ_[2]) (u:ℤ_[2]) : ℕ→ℂ
  | 0 => (Jcut o L (Right o e) 0)⁻¹
  | n+1 => Jcut o L (Cross o e u) n / 4096

variable {o} in
theorem FrameAt.law (h:FrameAt o (L:=L) e c Y) (hu:IsUnit u) (n:ℕ) (σ:ℂ→+*K₂) :
    let x := fun i => σ (Seed o L e u i)
    x (n+1)^2=x n*((48+4096*x n)*x (n+1)+1) := by
  have hs : Hop (4096 * Seed o L e u n) (4096 * Seed o L e u (n+1)) := by
    rw [Seed,mul_div_cancel₀ _ (by norm_num : (4096:ℂ)≠0)]
    cases n with
    | zero => rw [Seed,show (4096:ℂ)=2^12 by norm_num]; exact h.project hu
    | succ n =>
      rw [Seed,mul_div_cancel₀ _ (by norm_num : (4096:ℂ)≠0)]
      exact (h.up hu).next n
  have ht := hs.map σ
  rw [map_mul,map_mul,map_ofNat] at ht
  dsimp only
  linear_combination (1/16777216:K₂)*ht

end DotsCurve.Center.Receiver.CM.Tate.DyadicMarker
#print axioms DotsCurve.Center.Receiver.CM.Tate.DyadicMarker.FrameAt.project
#print axioms DotsCurve.Center.Receiver.CM.Tate.DyadicMarker.FrameAt.tripod
#print axioms DotsCurve.Center.Receiver.CM.Tate.DyadicMarker.FrameAt.law

end

/-! One fixed primitive test excludes bad residue over all odd additive
slices, including arbitrary intersections of odd auxiliary kernels.
The bound is independent of the slice index, the level and the embedding. -/
set_option maxHeartbeats 1000000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate.DyadicMarker
open scoped Classical nonZeroDivisors
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
open AstraQuadraticOrder Ideal IsUltrametricDist
local notation "K₂" => ℂ_[2]
variable {A : Type} [CommRing A] {p N : ℕ} {f : Form p N}
  (o : Oriented A f) {L : AddSubgroup A}

open Return
private theorem U_plus_close {u v : K₂} (hu : ‖u‖<1) (hv : ‖v‖<1) :
    ‖u+v‖<1 := (norm_add_le_max _ _).trans_lt (max_lt hu hv)

private theorem U_pow_close {u v : K₂} (hu : ‖u‖=1) (hv : ‖v‖=1)
    (h : ‖u-v‖<1) (m : ℕ) : ‖u^m-v^m‖<1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show u^(m+1)-v^(m+1)=(u^m-v^m)*u + v^m*(u-v) by ring]
    exact U_plus_close (by rw [norm_mul,hu,mul_one];exact ih)
      (by rw [norm_mul,norm_pow,hv,one_pow,one_mul];exact h)

private theorem U_nearby {u v : K₂} (hu : ‖u‖=1) (hv : ‖v‖=1)
    (h : ‖u-v‖<1) {m : ℕ} (hh : ‖v^m-1‖<1) : ‖u^m-1‖<1 := by
  rw [← sub_add_sub_cancel (u^m) (v^m) 1]
  exact U_plus_close (U_pow_close hu hv h m) hh

private theorem U_push_unit {u v : K₂} (hu : ‖u‖=1) (hv : ‖v‖=1)
    (h : ‖u-v^2‖<1) {m : ℕ} (hh : ‖v^m-1‖<1) : ‖u^m-1‖<1 := by
  apply U_nearby hu (show ‖v^2‖=1 by rw [norm_pow,hv,one_pow]) h
  rw [←pow_mul,mul_comm 2 m,pow_mul]
  simpa only [one_pow] using U_pow_close (u:=v^m) (v:=1)
    (by rw [norm_pow,hv,one_pow]) norm_one hh 2

private theorem power_back {x:ℕ→K₂}
    (h:∀ i,x (i+1)^2=x i*((48+4096*x i)*x (i+1)+1)) (h₀:‖x 0‖=1) :
    ∀ k, ‖x k‖=1 ∧ ∀ m:ℕ, ‖x k^m-1‖<1 → ‖x 0^m-1‖<1 := by
  intro k
  induction k with
  | zero => exact ⟨h₀,fun _ h=>h⟩
  | succ k ih =>
    obtain ⟨hu,hh⟩ := branch (h k) ih.1
    refine ⟨hu,fun m hm=>ih.2 m (U_push_unit ih.1 hu ?_ hm)⟩
    have hz : x (k+1)≠0 := norm_ne_zero_iff.mp (by rw [hu];norm_num)
    rw [div_sub_one (pow_ne_zero _ hz),norm_div,norm_pow,hu,one_pow,div_one] at hh
    exact hh.trans_lt (by norm_num)

open Polynomial in
theorem odd_vertical {P:ℤ[X]} (hP:P.map (Int.castRingHom (ZMod 2))≠0) :
    ∃B:ℕ, ∀{A:Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
      [Fintype (ClassGroup A)] {p N:ℕ} {π:A→+*ZMod N} {f:Form p N}
      (S:DyadicAt p π) (o:Oriented A f) [Ring.HasFiniteQuotients A] [Fact p.Prime]
      [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A] {σ:ℂ→+*K₂},
      (∀a,σ (o.i a)=incl (S.e a)) → B<p → 2∣N → p%8=7 →
      ∀(L:AddSubgroup A), OddSpan L → ∀ (u:ℤ_[2]ˣ) (k:ℕ),
      let g := σ (cusp ((cut L (Cross o S.e u) (k+1)).map o.i.toAddMonoidHom))
      ‖g‖=1 ∧ ‖P.eval₂ (Int.castRingHom K₂) g‖=1 := by
  obtain ⟨m,hm,g⟩ := modulus hP
  obtain ⟨B,h⟩ := exclude m hm
  refine ⟨B,?_⟩
  intro A _ _ _ _ p N π f S o _ _ _ _ σ hσ hp hd h₀ L hl u k
  obtain ⟨c,Y,hc⟩ := OddSpan.frame o S.e hl hd
  let z := σ (Jcut o L (Right o S.e) 0)
  have hz : Fingerprint p z := odd_marked S o hσ hd h₀ hl
  have hu : ‖z‖=1 := by
    obtain ⟨_,x,_,he,hx,_⟩ := hz
    exact he ▸ hx 0
  let x := fun i:ℕ=>σ (Seed o L S.e u i)
  have hx₀ : x 0=z⁻¹ := map_inv₀ _ _
  have hu₀ : ‖x 0‖=1 := by rw [hx₀,norm_inv,hu,inv_one]
  have hv := power_back (x:=x) (fun i=>hc.law u.isUnit i σ) hu₀ (k+1)
  let y := σ (Jcut o L (Cross o S.e u) k)
  have hy : x (k+1)=y/4096 := by unfold x y;rw [Seed,map_div₀,map_ofNat]
  obtain ⟨hw,hs⟩ := unit_formula (hy ▸ hv.1 : ‖y/4096‖=1)
  have hr : σ (cusp ((cut L (Cross o S.e u) (k+1)).map o.i.toAddMonoidHom)) =
      ((y+16)^3/y)⁻¹ := by
    rw [(hc.up u.isUnit).detect k,map_div₀,map_pow,map_add,map_ofNat,inv_div]
  dsimp only
  rw [hr]
  have ht : ‖((y+16)^3/y)⁻¹‖=1 := by rw [norm_inv,hw,inv_one]
  refine ⟨ht,le_antisymm (AxisPair.Drift.integral P ht) (le_of_not_gt ?_)⟩
  intro hbad
  have hh : ‖x (k+1)-((y+16)^3/y)⁻¹‖ < 1 := by
    rw [hy,norm_sub_rev]; exact hs.trans_lt (by norm_num)
  have he := hv.2 m (U_nearby hv.1 ht hh (g _ ht hbad))
  rw [hx₀,inv_pow,← one_div,div_sub_one (pow_ne_zero _
    (norm_ne_zero_iff.mp (by rw [hu];norm_num))),norm_div,norm_pow,hu,
    one_pow,div_one,norm_sub_rev] at he
  exact (h p hp Fact.out z hz).not_gt he

end DotsCurve.Center.Receiver.CM.Tate.DyadicMarker
#print axioms DotsCurve.Center.Receiver.CM.Tate.DyadicMarker.odd_vertical
