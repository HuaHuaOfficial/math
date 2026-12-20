import ReciprocalSums.LocalRamification.RamRootsAt

/-! Ordinary packets with true inertia translates. The exponent is
chosen only once, at the greatest height used. -/
set_option maxHeartbeats 1500000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate.Wire
open scoped Classical Topology
open IsUltrametricDist Filter
local notation "K₂" => ℂ_[2]
local notation "D" => ℤ → K₂

open Polynomial hiding coeffs
local notation "Poly" => Polynomial D

open DyadicMarker
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
variable {w₀:ℤ_[2]ˣ}
open ReciprocalSums.TateModule ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.Primary ReciprocalSums.Selmer
open ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.QuadraticOrders
variable {k:Type} [Field k] [CharP k 2] {ρ:ZI→+*k} {χ:Quad ℚ}
variable {g:cutGroup χ} {e:AA→+*K₂} {V:Type} {t:V→ℤ} {x f:V→K₂}

theorem screen_den {y:K₂} (h:‖y‖≤1) : ‖1+256*y‖=1 := by
  have hs : ‖(256:K₂)*y‖<1 := by
    rw [norm_mul,show (256:K₂)=(2:K₂)^8 by norm_num,norm_pow,two_norm]
    exact (mul_le_of_le_one_right (by positivity) h).trans_lt (by norm_num)
  have hn : ‖(256:K₂)*y‖<‖(1:K₂)‖ := by rwa [norm_one]
  rw [norm_add_eq_max_of_norm_ne_norm hn.ne',max_eq_left hn.le,norm_one]

theorem packet_screen (hx:∀v,‖x v‖<1) (w:V) (h:f∈packet t x) :
    (fun v=>screen (f v))∈packet t x := by
  let b : V→K₂ := 1+256*f
  have hb : b∈packet t x := (packet t x).add_mem (packet t x).one_mem
    ((packet t x).mul_mem (ofNat_mem (packet t x) 256) h)
  have hu : b⁻¹∈packet t x := packet_inv hx hb w (screen_den (packet_bound hx h w))
  convert (packet t x).mul_mem h ((packet t x).pow_mem hu 3) using 1
  ext v
  simp only [screen,div_eq_mul_inv,inv_pow,b,Pi.mul_apply,Pi.pow_apply,Pi.inv_apply,
    Pi.add_apply,Pi.one_apply,Pi.ofNat_apply]

theorem rotate_screen (hg:Rotor ρ w₀ g) (he:∀a:ZI,ρ a=0 ↔ ‖e (algebraMap ZI AA a)‖<1)
    {c u:D} {P:ℕ→Poly} (ht:Train c u P) (i:ℤ) {n:ℕ} {z:K₂} (hz:z^(2^n:ℕ)=1)
    {a:AA} (h:e a=screen (view P i (z-1))) :
    e (g.val a)=screen (view P i (z^(red n w₀.val).val-1)) := by
  let b (w:K₂) := view P i (w-1)
  have hu (w:K₂) (hw:w^(2^n:ℕ)=1) : (1+256*b w)^3≠0 := by
    apply pow_ne_zero
    apply norm_ne_zero_iff.mp
    have hv : ‖b w‖≤1 := le_of_tendsto (ht.tends i (close_root hw)).norm
      (Eventually.of_forall (fun l=>eval_bound (ht.jet l).good i (close_root hw).le))
    rw [screen_den hv]
    exact one_ne_zero
  let d := (red n w₀.val).val
  have hw' : (z^d)^(2^n:ℕ)=1 := by rw [←pow_mul,mul_comm d,pow_mul,hz,one_pow]
  have hd : e a*(1+256*b z)^3=b z := (eq_div_iff (hu z hz)).mp h
  let R := shadow e g.val
  have hv : (b z,b (z^d))∈R := moves_series hg e ht i hz
  have hp : (e a,e (g.val a))∈R := (graph e g.val).le_topologicalClosure (graph_pair e g.val _)
  have hh := R.sub_mem (R.mul_mem hp (R.pow_mem (R.add_mem R.one_mem
    (R.mul_mem (ofNat_mem R 256) hv)) 3)) hv
  change (e a*(1+256*b z)^3-b z,e (g.val a)*(1+256*b (z^d))^3-b (z^d))∈R at hh
  rw [hd,sub_self] at hh
  have ha := shadow_actual he hg (0:AA)
    (y:=e (g.val a)*(1+256*b (z^d))^3-b (z^d)) (by rw [map_zero];exact hh)
  rw [map_zero,map_zero] at ha
  exact (eq_div_iff (hu _ hw')).mpr (sub_eq_zero.mp ha.symm)

/-- The ordinary normalisation loses no information on the whole unit ball. -/
theorem screen_inj {x y:K₂} (hx:‖x‖≤1) (hy:‖y‖≤1) (he:screen x=screen y) : x=y := by
  have den (z:K₂) (hz:‖z‖≤1) : (1+256*z)^3≠0 :=
    pow_ne_zero _ (norm_ne_zero_iff.mp (by rw [screen_den hz];exact one_ne_zero))
  have h := (div_eq_div_iff (den x hx) (den y hy)).mp he
  let b := (256:K₂)^2*x*y*(3+256*(x+y))
  have h0 : (x-y)*(1-b)=0 := by
    unfold b
    linear_combination h
  have h1 : ‖(256:K₂)‖<1 := by
    rw [show (256:K₂)=2^8 by norm_num,norm_pow,two_norm];norm_num
  have h2 : ‖3+256*(x+y)‖≤1 := by
    apply add_norm_le
    · exact norm_natCast_le_one K₂ 3
    rw [norm_mul]
    exact mul_le_one₀ h1.le (norm_nonneg _) (add_norm_le hx hy)
  have h3 : ‖b‖<1 := by
    rw [show b=(256:K₂)*((256:K₂)*x*y*(3+256*(x+y))) by unfold b;ring,norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans_lt h1
    rw [norm_mul,norm_mul,norm_mul]
    exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ h1.le (norm_nonneg _) hx)
      (norm_nonneg _) hy) (norm_nonneg _) h2
  have hb : 1-b≠0 := sub_ne_zero.mpr (fun ha=>by rw [←ha,norm_one] at h3;exact lt_irrefl _ h3)
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hb)

theorem Arc.primitive {P:ℕ→Poly} {x η:ℕ→K₂} (h:Arc P x η) (n:ℕ) :
    IsPrimitiveRoot (η n) (2^n:ℕ) := by
  obtain ⟨j,hj,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one (h.pow n))
  have ht : j=n := by
    cases n with
    | zero => omega
    | succ n =>
      by_contra hf
      have hl : η (n+1)^(2^n:ℕ)=1 :=
        orderOf_dvd_iff_pow_eq_one.mp (by rw [he];exact pow_dvd_pow _ (by omega))
      rw [h.minus] at hl
      norm_num at hl
  rw [←show orderOf (η n)=2^n by rw [he,ht]]
  exact IsPrimitiveRoot.orderOf _

open AxisPair.PrincipalTest
variable {A : Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Fintype (ClassGroup A)] {p N : ℕ} {π : A →+* ZMod N} {f₀ : Form p N}
    [Ring.HasFiniteQuotients A] [Fact p.Prime]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
    {L:AddSubgroup A} {ιc:AA→+*ℂ} {σ:ℂ→+*K₂}
    {g':cutGroup χ} {w':ℤ_[2]ˣ}

theorem Rotor.same_j_iff (S:DyadicAt p π) (o:Oriented A f₀)
    (hσ:∀a,σ (o.i a)=incl (S.e a)) (he:∀a:ZI,ρ a=0 ↔ ‖σ (ιc (algebraMap ZI AA a))‖<1)
    (hd:2∣N) (hm:p%8=7) (h:OddSpan L) (u:ℤ_[2]ˣ) {n:ℕ} (hn:0<n)
    (hg:Rotor ρ w₀ g) (hg':Rotor ρ w' g')
    (hj:ιc (coordJ ιc o (cut L (Cross o S.e u) n))=invJ o (cut L (Cross o S.e u) n)) :
    g.val (coordJ ιc o (cut L (Cross o S.e u) n)) =
      g'.val (coordJ ιc o (cut L (Cross o S.e u) n)) ↔ red n w₀.val=red n w'.val := by
  obtain ⟨P,c,t,_,_,hu,ht,hr⟩ := ordinary_arc S o hd hm h σ hσ
  obtain ⟨η,hη⟩ := hr u
  let a:=coordJ ιc o (cut L (Cross o S.e u) n)
  have ha : (σ.comp ιc) a⁻¹=screen (view P (-↑n) (η n-1)) := by
    unfold a
    rw [RingHom.comp_apply,map_inv₀,hj,invJ,inv_inv,Tate.DyadicMarker.vertical S o hd h u hn,
      screen_map,hη.formula]
  have hrot {w:ℤ_[2]ˣ} {σ₁:cutGroup χ} (hr₁:Rotor ρ w σ₁) :=
    rotate_screen hr₁ (e:=σ.comp ιc) he ht _ (hη.pow n) ha
  have hsmall (d:ℕ) : ‖η n^d-1‖<1 :=
    close_root (n:=n) (by rw [←pow_mul,mul_comm d,pow_mul,hη.pow,one_pow])
  have hball (d:ℕ) : ‖view P (-↑n) (η n^d-1)‖≤1 :=
    le_of_tendsto (ht.tends _ (hsmall d)).norm (Eventually.of_forall
      (fun l=>eval_bound (ht.jet l).good _ (hsmall d).le))
  change g.val a=g'.val a ↔ _
  rw [←inv_inj,←map_inv₀,←map_inv₀,←(σ.comp ιc).injective.eq_iff,hrot hg,hrot hg']
  constructor
  · intro hh
    have hv := screen_inj (hball _) (hball _) hh
    have hp := ht.norm hu (-↑n) (hsmall (red n w₀.val).val) (hsmall (red n w'.val).val)
    rw [hv,sub_self,norm_zero,sub_sub_sub_cancel_right] at hp
    exact ZMod.val_injective _ ((hη.primitive n).pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
      (sub_eq_zero.mp (norm_eq_zero.mp hp.symm)))
  intro hh
  rw [hh]

def RootAt (M l:ℕ) (ζ:K₂) := ζ^(2^(M-l):ℕ)

theorem root_power {M:ℕ} {ζ:K₂} (hz:ζ^(2^M:ℕ)=1) (l:ℕ) (hl:l≤M) :
    RootAt M l ζ^(2^l:ℕ)=1 := by
  rw [RootAt,←pow_mul,←pow_add,Nat.sub_add_cancel hl,hz]

theorem arc_exponent {P:ℕ→Poly} {χ η:ℕ→K₂} (hη:Arc P χ η)
    {M:ℕ} {ζ:K₂} (hζ:IsPrimitiveRoot ζ (2^M:ℕ)) :
    ∃ a:ℕ, ∀ j i:ℕ,j ≤ i → i ≤ M → η (i-j)=(RootAt M i ζ)^(a*2^j:ℕ) := by
  obtain ⟨a,_,ha⟩ := hζ.eq_pow_of_pow_eq_one (hη.pow M)
  have stepη (l n:ℕ) : η (l+n)^(2^n:ℕ)=η l := by
    induction n with
    | zero => simp
    | succ n ih => rw [show l+n.succ=l+n+1 by omega,pow_succ',pow_mul,hη.up,ih]
  refine ⟨a,?_⟩
  intro j i hj hi
  have hmi : i-j+(M-i+j)=M := by omega
  have he := stepη (i-j) (M-i+j)
  rw [hmi,←ha] at he
  rw [←he,RootAt,←pow_mul,←pow_mul,pow_add]
  congr 1
  ac_rfl

structure Grid (V:Type) where
  top : ℕ
  ζ : K₂
  prim : IsPrimitiveRoot ζ (2^top:ℕ)
  atLevel : V→ℕ
  cap : ∀v, atLevel v ≤ top
  turn : V→ℤ_[2]ˣ
  base : V

namespace Grid

def clock (s:Grid V) (v:V) : ℤ := -(s.atLevel v:ℤ)
def expo (s:Grid V) (v:V) := (red (s.atLevel v) (s.turn v).val).val
def arg (s:Grid V) (v:V) := (RootAt s.top (s.atLevel v) s.ζ)^(s.expo v:ℕ)-1
def row (s:Grid V) := packet s.clock s.arg

theorem powers (s:Grid V) (v:V) (a:ℕ) :
    (1+s.arg v)^a = (RootAt s.top (s.atLevel v) s.ζ)^(s.expo v*a:ℕ) := by
  rw [arg,show ∀z:K₂,1+(z-1)=z by intro z;ring,←pow_mul]

theorem close (s:Grid V) (v:V) (a:ℕ) : ‖(1+s.arg v)^a-1‖<1 := by
  have hm := root_power s.prim.pow_eq_one (s.atLevel v) (s.cap v)
  apply close_root (n:=s.atLevel v)
  rw [s.powers,←pow_mul,mul_comm _ (2^(s.atLevel v)),pow_mul,hm,one_pow]

theorem small (s:Grid V) (v:V) : ‖s.arg v‖<1 := by
  simpa only [pow_one,show 1+s.arg v-1=s.arg v by ring] using s.close v 1

theorem read (s:Grid V) {c u:D} {P:ℕ→Poly} (hp:Train c u P) (i:ℤ) (a:ℕ) :
    (fun v=>screen (view P (s.clock v+i) ((1+s.arg v)^a-1)))∈s.row := by
  apply packet_screen s.small s.base
  refine packet_view hp (f:=fun v=>(1+s.arg v)^a-1) ?_ i (fun v=>s.close v a)
  exact s.row.sub_mem (s.row.pow_mem (s.row.add_mem s.row.one_mem
    (at_X s.clock s.arg)) a) s.row.one_mem

end Grid
end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate.Wire

namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate.DyadicMarker
open scoped Classical nonZeroDivisors
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open ReciprocalSums.QuadraticOrders Ideal IsUltrametricDist
local notation "K₂" => ℂ_[2]
variable {A : Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Fintype (ClassGroup A)] {p N : ℕ} {π : A →+* ZMod N} {f : Form p N}
    (S : DyadicAt p π) (o : Oriented A f)
    [Ring.HasFiniteQuotients A] [Fact p.Prime]
    {L : AddSubgroup A}


open Return Wire
open ReciprocalSums.TateModule ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.Primary ReciprocalSums.Selmer
open ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.Derivative
variable [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
variable {k:Type} [Field k] [CharP k 2] {ρ:ZI→+*k} {χ:Quad ℚ}
variable {g:ℤ_[2]ˣ→cutGroup χ} {ιc:AA→+*ℂ} {σ:ℂ→+*K₂} {V:Type}

def entry (o:Oriented A f) (e:A→+*ℤ_[2]) (L:AddSubgroup A) (u:ℤ_[2]ˣ) (j l:ℕ) :=
  cusp ((if l=0 then cut L (Right o e) j else cut L (Cross o e u) (l-j)).map
    o.i.toAddMonoidHom)

/-- Same polynomial closure and the same ordinary chart at every slot.
The exponent identifying the primitive charts is chosen at the top,
not separately at each height. At level zero the direction is Right. -/
theorem simultaneous (hd:2∣N) (hm:p%8=7) (h:OddSpan L)
    (hσ:∀a,σ (o.i a)=incl (S.e a)) (u:ℤ_[2]ˣ) (j:ℕ)
    (hg:∀w,Rotor ρ w (g w)) (he:∀a:ZI,ρ a=0 ↔ ‖σ (ιc (algebraMap ZI AA a))‖<1)
    (s:Grid V) (hj:∀v,s.atLevel v=0 ∨ j<s.atLevel v)
    (a:V→AA) (ha:∀v,ιc (a v)=entry o S.e L u j (s.atLevel v)) :
    (fun v=>σ (ιc ((g (s.turn v)).val (a v))))∈s.row := by
  obtain ⟨P,c,t,hc,hz,_,ht,hr⟩ := ordinary_arc S o hd hm h σ hσ
  obtain ⟨η,hη⟩ := hr u
  obtain ⟨d,hb⟩ := arc_exponent hη s.prim
  let b := d*2^j
  let w (v:V) := (RootAt s.top (s.atLevel v) s.ζ)^b
  have hw (v:V) : w v^(2^(s.atLevel v):ℕ)=1 := by
    unfold w
    rw [←pow_mul,mul_comm b,pow_mul,root_power s.prim.pow_eq_one _ (s.cap v),one_pow]
  have hs (v:V) :
      (σ.comp ιc) (a v)=screen (view P (s.clock v+j) (w v-1)) := by
    rw [RingHom.comp_apply,ha,entry]
    rcases hj v with hv|hv
    · have hi : w v=1 := by simpa [hv] using hw v
      rw [if_pos hv,horizontal_chart S o hd hm h hc hz,hi,sub_self,ht.begins,Grid.clock,hv]
      simp
    rw [if_neg (show s.atLevel v≠0 by omega),Tate.DyadicMarker.vertical S o hd h u (show 0<s.atLevel v-j by omega),
      screen_map,hη.formula,hb j _ hv.le (s.cap v),Grid.clock]
    exact congrArg (fun b : ℤ => screen (view P b (w v-1)))
      (show -((s.atLevel v-j:ℕ):ℤ) = -(s.atLevel v:ℤ)+(j:ℤ) by omega)
  convert s.read ht (j:ℤ) b using 1
  funext v
  rw [s.powers,mul_comm (s.expo v) b,pow_mul]
  exact rotate_screen (hg _) (e:=σ.comp ιc) he ht _ (hw v) (hs v)

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate.DyadicMarker
