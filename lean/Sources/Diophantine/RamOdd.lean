import DotsRamOrdinary
import ReceiverCMVertical

/-! Odd prime-to-2 level is allowed inside the lattice itself, not
as a separate choice of a new maximal CM order. -/
set_option maxHeartbeats 1000000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate.DyadicMarker
open scoped Classical nonZeroDivisors
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
open AstraQuadraticOrder Ideal IsUltrametricDist
local notation "K₂" => ℂ_[2]
variable {A : Type} [CommRing A] {p N : ℕ} {f : Form p N}
  (o : Oriented A f) {L : AddSubgroup A}

/-- No bound on the prime-to-2 part; in particular it can be chosen
*after* the discriminant. -/
def OddSpan (L : AddSubgroup A) : Prop :=
  ∃ d : ℕ, Odd d ∧ ∀ a:A, (d:A)*a ∈ L

theorem OddSpan.ker {m : ℕ} (h : OddSpan L)
    (hm : Odd m) (φ : A →+ ZMod m) : OddSpan (L ⊓ φ.ker) := by
  obtain ⟨d,hd,hL⟩ := h
  refine ⟨d*m,hd.mul hm,fun a=>⟨?_,?_⟩⟩
  · rw [Nat.cast_mul,mul_assoc]
    exact hL _
  change φ ((↑(d*m):A)*a) = 0
  rw [Nat.cast_mul,mul_comm (d:A),mul_assoc,←nsmul_eq_mul,map_nsmul,nsmul_eq_mul,
    ZMod.natCast_self,zero_mul]

def Pair (L : AddSubgroup A) (Y c : A) : Prop :=
  ∀ x:A, x∈L ↔ ∃ r s:ℤ, x=(r:A)*Y+s*c

theorem OddSpan.pair [Fact p.Prime] (h : OddSpan L) :
    ∃ c:ℤ, ∃ Y:A, 0<c ∧ 0<(o.i Y).im ∧ Pair L Y c := by
  obtain ⟨m,hm,hL⟩ := h
  have hn : 0 < (m:ℤ) := by obtain ⟨k,rfl⟩ := hm; omega
  obtain ⟨a,b,c,hb,hc,h⟩ := Lambda.basis o (T:=L) hn
    (by simpa using hL 1) (by simpa using hL o.root)
  refine ⟨c,a+b*o.root,hc,?_,h⟩
  have hb' : 0<(b:ℝ) := by exact_mod_cast hb
  simpa [o.at_root] using mul_pos hb' f.w_im

theorem Pair.flip {Y c:A} (h:Pair L Y c) : Pair L (-c) Y := by
  intro x
  rw [h]
  constructor
  · rintro ⟨r,s,rfl⟩;refine ⟨-s,r,?_⟩;push_cast;ring
  rintro ⟨r,s,rfl⟩;refine ⟨s,-r,?_⟩;push_cast;ring

theorem Pair.shift {Y c:A} (h:Pair L Y c) (k:ℤ) : Pair L (Y+k*c) c := by
  intro x
  rw [h]
  constructor
  · rintro ⟨r,s,rfl⟩;refine ⟨r,s-r*k,?_⟩;push_cast;ring
  rintro ⟨r,s,rfl⟩;refine ⟨r,s+r*k,?_⟩;push_cast;ring

theorem keep (φ:A→+ℤ_[2]) (i:ℤ) (x:A) :
    φ ((i:A)*x)=(i:ℤ_[2])*φ x := by rw [←zsmul_eq_mul,map_zsmul,zsmul_eq_mul]

def Left (e:A→+*ℤ_[2]) := e.toAddMonoidHom
def Right (e:A→+*ℤ_[2]) := (e.comp o.twin).toAddMonoidHom
def Cross (e:A→+*ℤ_[2]) (u:ℤ_[2]) : A→+ℤ_[2] where
  toFun := diff o e u
  map_zero' := by simp [diff]
  map_add' := by intro a b; simp only [diff,map_add];ring

variable (e:A→+*ℤ_[2])

theorem OddSpan.onto (h:OddSpan L) (hd:2∣N) (a b:ZMod 2) :
    ∃x∈L, red 1 (e x)=a ∧ red 1 (e (o.twin x))=b := by
  obtain ⟨m,hm,hL⟩ := h
  obtain ⟨P,hl,hr⟩ := dyadic_pair o hd e 1
  obtain ⟨x,hx,hx'⟩ := P.onto a b
  rw [hl,RingHom.comp_apply] at hx
  rw [hr,RingHom.comp_apply,RingHom.comp_apply] at hx'
  have aux : (m:ZMod 2) = 1 := by
    obtain ⟨k,rfl⟩ := hm
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    rw [show (2:ZMod 2)=0 by decide,zero_mul,zero_add]
  exact ⟨m*x,hL x,by rw [map_mul,map_mul,map_natCast,map_natCast,aux,hx,one_mul],
    by rw [map_mul,map_mul,map_mul,map_natCast,map_natCast,map_natCast,aux,hx',one_mul]⟩

def FrameAt (c:ℤ) (Y:A) : Prop :=
  0<c ∧ 0<(o.i Y).im ∧ Pair L Y c ∧ red 1 (e c)=1 ∧
  red 1 (e Y)=0 ∧ red 1 (e (o.twin Y))=1

theorem OddSpan.frame [Fact p.Prime] (h:OddSpan L) (hd:2∣N) :
    ∃ c:ℤ, ∃ Y:A, FrameAt o (L:=L) e c Y := by
  obtain ⟨c,Y,hc,hy,hb⟩ := OddSpan.pair o h
  have data (a b:ZMod 2) : ∃ i j:ZMod 2,
      i*red 1 (e Y)+j*red 1 (e c)=a ∧ i*red 1 (e (o.twin Y))+j*red 1 (e c)=b := by
    obtain ⟨x,hx,ha,hb'⟩ := OddSpan.onto o e h hd a b
    obtain ⟨i,j,rfl⟩ := (hb x).mp hx
    refine ⟨i,j,?_⟩
    simpa only [map_add,map_mul,map_intCast] using And.intro ha hb'
  obtain ⟨i,j,h0,h1⟩ := data 0 1
  obtain ⟨s,t,h2,_⟩ := data 1 0
  have he : red 1 (e c)=1 := by
    by_contra hn
    have hz := (show ∀ a:ZMod 2, a≠1→a=0 by decide) _ hn
    rw [hz,mul_zero,add_zero] at h0 h1 h2
    exact (show ∀ a b d f:ZMod 2, a*b=0→a*d=1→f*b=1→False by decide) _ _ _ _ h0 h1 h2
  have hr : red 1 (e (o.twin Y))-red 1 (e Y)=1 :=
    (show ∀ a b d f:ZMod 2, a*b+d=0→a*f+d=1→f-b=1 by decide) _ _ _ _ h0 h1
  obtain ⟨k,hk⟩ := ZMod.intCast_surjective (-(red 1 (e Y)))
  refine ⟨c,Y+k*c,hc,by simpa using hy,hb.shift k,he,?_,?_⟩
  · rw [map_add,map_mul,map_add,map_mul,he,mul_one,map_intCast,map_intCast,hk,add_neg_cancel]
  · have hc' : red 1 (e (o.twin c))=1 := by simpa using he
    rw [map_add,map_mul,map_add,map_mul,map_add,map_mul,hc',mul_one,
      map_intCast,map_intCast,map_intCast,hk,←sub_eq_add_neg]
    exact hr

end DotsCurve.Center.Receiver.CM.Tate.DyadicMarker
#print axioms DotsCurve.Center.Receiver.CM.Tate.DyadicMarker.OddSpan.ker
#print axioms DotsCurve.Center.Receiver.CM.Tate.DyadicMarker.OddSpan.frame

end

/-! All successive 2-power kernels in one odd-index lattice.
The functional is additive; this includes both horizontal rows and
every old conductor lift, with the same auxiliary prime-to-2 level. -/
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
local notation "Δ" => ModularForm.discriminant

def cut (L:AddSubgroup A) (φ:A→+ℤ_[2]) (m:ℕ) : AddSubgroup A :=
  L ⊓ ((red m).toAddMonoidHom.comp φ).ker

theorem cut_iff (φ:A→+ℤ_[2]) (m:ℕ) (x:A) :
    x∈cut L φ m ↔ x∈L ∧ (2:ℤ_[2])^m ∣ φ x := by
  rw [←red_zero]; rfl

theorem cut_zero (φ:A→+ℤ_[2]) : cut L φ 0 = L := by
  ext x
  simp [cut_iff]

def Dcut (L:AddSubgroup A) (φ:A→+ℤ_[2]) (m:ℕ) : ℂ :=
  Delta ((cut L φ m).map o.i.toAddMonoidHom)
def Jcut (L:AddSubgroup A) (φ:A→+ℤ_[2]) (m:ℕ) : ℂ :=
  Dcut o L φ m / Dcut o L φ (m+1)

variable {φ:A→+ℤ_[2]} {Y c:A}

structure Regular (L:AddSubgroup A) (φ:A→+ℤ_[2]) (Y c:A) : Prop where
  gen : Pair L Y c
  unit : IsUnit (φ c)
  nz : o.i c≠0
  pos : 0<(o.i Y/o.i c).im

variable {o}

theorem Regular.lift (h:Regular o L φ Y c) (m:ℕ) :
    ∃ j:ℤ, (2:ℤ_[2])^m ∣ φ (Y+j*c) := by
  obtain ⟨t,ht⟩ := ((h.unit.map (red m)).dvd : red m (φ c) ∣ -red m (φ Y))
  obtain ⟨j,hj⟩ := ZMod.intCast_surjective t
  refine ⟨j,?_⟩
  rw [←red_zero,map_add,keep,map_add,map_mul,map_intCast,hj,mul_comm t,←ht,add_neg_cancel]

theorem Pair.cut_at (h:Pair L Y c) (hu:IsUnit (φ c))
    {m:ℕ} (hd:(2:ℤ_[2])^m ∣ φ Y) :
    Pair (cut L φ m) Y (2^m*c) := by
  have hm (r s:ℤ) : (r*Y+s*c)∈cut L φ m ↔ (2:ℤ)^m ∣ s := by
    rw [cut_iff,and_iff_right ((h _).mpr ⟨r,s,rfl⟩),map_add,keep,keep,
      dvd_add_right (dvd_mul_of_dvd_right hd _),unit_factor hu,
      ←red_zero,map_intCast,CharP.intCast_eq_zero_iff]
    push_cast; rfl
  intro x
  constructor
  · intro hx
    obtain ⟨r,s,rfl⟩ := (h x).mp hx.1
    obtain ⟨a,rfl⟩ := (hm r s).mp hx
    refine ⟨r,a,?_⟩;push_cast;ring
  rintro ⟨r,s,rfl⟩
  convert (hm r (2^m*s)).mpr (dvd_mul_right _ _) using 1
  push_cast;ring

def point {ω:ℂ} (h:0<ω.im) (m:ℕ) (j:ℤ) : ℍ :=
  ⟨(ω+j)/2^m,by
    rw [div_eq_mul_inv,← Complex.ofReal_ofNat 2,← Complex.ofReal_pow,← Complex.ofReal_inv]
    simp only [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,
      zero_add,Complex.add_im,Complex.intCast_im,add_zero]
    exact mul_pos h (show (0:ℝ)<(2^m)⁻¹ by positivity)⟩

def Regular.chart (h:Regular o L φ Y c) {j:ℤ} {m:ℕ}
    (hj:(2:ℤ_[2])^m ∣ φ (Y+j*c)) :
    Chart ((cut L φ m).map o.i.toAddMonoidHom) := by
  have hy := h.nz
  have he (r s:ℤ) :
      o.i (r*(Y+j*c)+s*(2^m*c)) = 2^m*o.i c*(r*(point h.pos m j:ℂ)+s) := by
    simp only [map_mul,map_add,map_intCast,map_ofNat,map_pow,point]
    field_simp
  refine ⟨2^m*o.i c,point h.pos m j,mul_ne_zero (pow_ne_zero m (by norm_num)) hy,?_⟩
  have hb := (h.gen.shift j).cut_at h.unit hj
  intro x
  constructor
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨r,s,rfl⟩ := (hb t).mp ht
    exact ⟨r,s,he r s⟩
  rintro ⟨r,s,rfl⟩
  exact ⟨_,(hb _).mpr ⟨r,s,rfl⟩,he r s⟩

theorem Regular.at_point (h:Regular o L φ Y c) {j:ℤ} {m:ℕ}
    (hj:(2:ℤ_[2])^m ∣ φ (Y+j*c)) :
    Dcut o L φ m = Δ (point h.pos m j)/(2^m*o.i c)^12 :=
  Delta_chart (h.chart hj)

theorem Regular.nonzero (h:Regular o L φ Y c) (m:ℕ) : Dcut o L φ m ≠ 0 := by
  obtain ⟨j,hj⟩ := h.lift m
  unfold Dcut
  rw [Delta_chart (h.chart hj)]
  exact Chart.value_ne _

theorem Regular.next (h:Regular o L φ Y c) (n:ℕ) :
    Hop (Jcut o L φ n) (Jcut o L φ (n+1)) := by
  obtain ⟨j,hj⟩ := h.lift (n+2)
  let z := point h.pos (n+2) j
  let w := point h.pos (n+2) (j+2^(n+1))
  let u := point h.pos (n+1) j
  let v := point h.pos n j
  have hw : (w:ℂ)=z+1/2 := by
    simp only [w,z,point]; push_cast
    rw [pow_succ 2 (n+1)];field_simp;ring
  have hu : (u:ℂ)=2*z := by simp only [z,u,point];rw [pow_succ 2 (n+1)];field_simp
  have hv : (v:ℂ)=2*u := by simp only [u,v,point];rw [pow_succ 2 n];field_simp
  let d := Δ w / (2^(n+2)*o.i c)^12
  have hy := h.nz
  have ht : 2^12*Dcut o L φ (n+2)+2^12*d+Dcut o L φ n= -48*Dcut o L φ (n+1) := by
    rw [h.at_point hj,h.at_point (dvd_trans (pow_dvd_pow _ (show n ≤ n+2 by omega)) hj),
      h.at_point (dvd_trans (pow_dvd_pow _ (show n+1 ≤ n+2 by omega)) hj)]
    have he := tri hw hu hv
    simp only [d,pow_succ (2:ℂ) (n+1),pow_succ (2:ℂ) n]
    field_simp
    linear_combination he
  have hp : 2^12*Dcut o L φ (n+2)*d*Dcut o L φ n= -(Dcut o L φ (n+1))^3 := by
    rw [h.at_point hj,h.at_point (dvd_trans (pow_dvd_pow _ (show n ≤ n+2 by omega)) hj),
      h.at_point (dvd_trans (pow_dvd_pow _ (show n+1 ≤ n+2 by omega)) hj)]
    have he := disc hw hu hv
    simp only [d,pow_succ (2:ℂ) (n+1),pow_succ (2:ℂ) n]
    field_simp
    linear_combination he
  have hr := triangle (a:=Dcut o L φ n/2^12) (c:=d)
    (h.nonzero (n+2)) (h.nonzero (n+1)) (by linear_combination ht)
    (by linear_combination hp)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℂ)^12≠0)] at hr
  exact hr

end DotsCurve.Center.Receiver.CM.Tate.DyadicMarker
#print axioms DotsCurve.Center.Receiver.CM.Tate.DyadicMarker.Regular.next
#print axioms DotsCurve.Center.Receiver.CM.Tate.DyadicMarker.Regular.nonzero
