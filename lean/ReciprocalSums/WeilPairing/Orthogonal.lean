import ReciprocalSums.WeilPairing.Binary
import ReciprocalSums.DescentCohomology.CTEight
import ReciprocalSums.TameSymbols.Cup
import ReciprocalSums.Arithmetic.KummerExact

/-! # The three actual tests for a dyadic Kummer class
No dimension or Tate duality input. On the level-two torsion the two
marked points read the signed coordinates. Three soluble coverings
therefore force exactly the desired two square classes. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace ReciprocalSums.WeilPairing.Dyadic
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.Selmer ReciprocalSums.WeilPairing.Descent Filter
open scoped Classical Topology

local notation "F" => ℚ_[2]
variable {m:F} (hm:m≠0) (hl:m≠1)

def Killed (n:ℕ) (c:ZOne m) : Prop := ∀g:Γ F, ((2:ℕ)^n) • c.val g=0

def Stable (n:ℕ) (P:Geom m) : Prop :=
  ∀g:Γ F, act m g (((2:ℕ)^n) • P)=((2:ℕ)^n) • P

def Tested (n:ℕ) (c:ZOne m) (P:Geom m) : Prop :=
  Split ⊤ ((2:ℕ)^n) (fun g h=>pairing hm hl n (c.val g) (act m g (act m h P-P)))

def Orthogonal (n:ℕ) (c:ZOne m) : Prop := ∀P:Geom m,Stable n P→Tested hm hl n c P

lemma decode_zero {χ ψ:Quad F} {φ:Γ F→Γ F→(Ω F)ˣ}
    (h:Split ⊤ 2 φ) (e:∀g h,φ g h=encode F (ReciprocalSums.TameSymbols.bits χ g*ReciprocalSums.TameSymbols.bits ψ h)) :
    ReciprocalSums.TameSymbols.CupZero χ ψ:=by
  obtain ⟨b,hb,eb⟩:=h
  refine ⟨fun g=>decode (b g),fun g=>(hb g).mono fun j u=>congrArg decode u,?_⟩
  intro g hg j hj
  apply injective_encode F
  rw [←e,(eb g hg).2 j hj,encode_sub,encode_add,encode_decode (eb g hg).1,
    encode_decode (eb j hj).1,encode_decode (eb (g*j) (Subgroup.mem_top _)).1,
    Descent.boundary,fixed_two (eb j hj).1]

private lemma sign_read (χ:Quad F) (g:Γ F) :
    (encode F (ReciprocalSums.TameSymbols.bits χ g)).val=ReciprocalSums.Selmer.sign (Ω F) (χ g):=by
  rcases Int.units_eq_one_or (χ g) with e|e <;> simp [ReciprocalSums.TameSymbols.bits,e,encode]

private lemma sign_inv (i:ZMod 2) : (encode F i)⁻¹=encode F i:=by
  exact inv_eq_of_mul_eq_one_right (by rw [←sq];exact encode_order _)

private lemma null_read (P:Geom m):pairing hm hl 1 P 0=1:=
  congrArg Additive.toMul ((native hm hl).at_null 2 P)

lemma left_read (χ ψ ρ:Quad F) (g h:Γ F) :
    pairing hm hl 1 (geomTor hm hl (χ g) (ψ g)) (geomTor hm hl 1 (ρ h)) =
    encode F (ReciprocalSums.TameSymbols.bits χ g * ReciprocalSums.TameSymbols.bits ρ h):=by
  rcases Int.units_eq_one_or (ρ h) with e|e
  · have hz:geomTor hm hl 1 1=0:=tor11 _ _
    rw [e,hz,null_read]
    simp [ReciprocalSums.TameSymbols.bits,e,encode]
  have he:pairing hm hl 1 (geomTor hm hl 1 (-1)) (geomTor hm hl (χ g) (ψ g))=
      encode F (ReciprocalSums.TameSymbols.bits χ g):=
    Units.ext ((tor_read hm hl _ _).1.trans (sign_read χ g).symm)
  have hb:ReciprocalSums.TameSymbols.bits ρ h=1:=by simp [ReciprocalSums.TameSymbols.bits,e]
  rw [e,pairing_flip,he,sign_inv,hb,mul_one]

lemma right_read (χ ψ ρ:Quad F) (g h:Γ F) :
    pairing hm hl 1 (geomTor hm hl (χ g) (ψ g)) (geomTor hm hl (ρ h) 1) =
    encode F (ReciprocalSums.TameSymbols.bits ψ g * ReciprocalSums.TameSymbols.bits ρ h):=by
  rcases Int.units_eq_one_or (ρ h) with e|e
  · have hz:geomTor hm hl 1 1=0:=tor11 _ _
    rw [e,hz,null_read]
    simp [ReciprocalSums.TameSymbols.bits,e,encode]
  have he:pairing hm hl 1 (geomTor hm hl (-1) 1) (geomTor hm hl (χ g) (ψ g))=
      encode F (ReciprocalSums.TameSymbols.bits ψ g):=
    Units.ext ((tor_read hm hl _ _).2.trans (sign_read ψ g).symm)
  have hb:ReciprocalSums.TameSymbols.bits ρ h=1:=by simp [ReciprocalSums.TameSymbols.bits,e]
  rw [e,pairing_flip,he,sign_inv,hb,mul_one]

lemma actual_test {χ ψ:Quad F} {c:ZOne m} (h:Orthogonal hm hl 1 c)
    (s:Trivial hm hl χ ψ) :
    Split ⊤ 2 (fun g j=>pairing hm hl 1 (c.val g) (geomTor hm hl (χ j) (ψ j))):=by
  obtain ⟨P,hP⟩:=s
  have he:Stable 1 P:=by
    intro g
    rw [pow_one,two_smul,act_add,hP g,add_add_add_comm,geomTor_double,add_zero]
  have u:=h P he
  unfold Tested at u
  simpa only [pow_one,hP,add_sub_cancel_left,geomTor_fixed] using u

open ReciprocalSums.Diophantine.Cover ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.HilbertSymbols

lemma h_five (x:F):H x 5=ReciprocalSums.HilbertSymbols.ord x:=by
  have hv:‖((5:ℤ):F)‖=1:=by simpa using FiveTermTwo.norm_five
  have he:digit8 (5:F)=((5:ℤ):ZMod 8):=by simpa using digit8_int 5 hv
  have ha:eps (5:F)=0:=by rw [eps,he];decide
  have hb:omg (5:F)=1:=by rw [omg,he];decide
  rw [H_two,Htwo,ha,hb,ord_unit FiveTermTwo.norm_five]
  ring

lemma h_minus (x:F):H x (-1)=eps x:=by
  rw [H_two,Htwo,eps_neg_one,omg_neg_one,ord_unit (show ‖(-1:F)‖=1 by simp)]
  ring

lemma h_even {x:F} (h:H x 5≠1):Even x.valuation:=by
  rcases Int.even_or_odd x.valuation with he|ho
  · exact he
  exact False.elim (h ((h_five x).trans (ord_odd ho)))

lemma h_neg (j:Bool):H (signed true j) (-1)=1:=by
  cases j
  · change H (-(1:F)) (-1)=1
    rw [h_minus,eps_neg_one]
  change H (-(5:F)) (-1)=1
  rw [←neg_one_mul, ReciprocalSums.HilbertSymbols.mul_left (by simp) (by norm_num),h_minus,eps_neg_one,
    ReciprocalSums.HilbertSymbols.symm 5,h_five,ord_unit (show ‖(-1:F)‖=1 by simp),add_zero]

include hm hl in
lemma three_covers {x y:F} (hx:x≠0) (hy:y≠0)
    (h4:(1-m).valuation=4) (hx₅:H x 5≠1) (hx₁:H x (-1)≠1)
    (hy₅:H y 5≠1) : Cover m x y:=by
  obtain ⟨i,j,hij⟩:=even_class hx (h_even hx₅)
  have he:i=false:=by
    cases i
    · rfl
    exact False.elim (hx₁ ((class_left hx (signed_ne true j) hij (-1)).trans (h_neg j)))
  subst i
  obtain ⟨a,b,hab⟩:=even_class hy (h_even hy₅)
  have c:=cover_product hm hl (pos_ne j) one_ne_zero one_ne_zero (signed_ne a b)
    (left_cover hm hl h4 j) (right_cover h4 a b)
  rw [mul_one,one_mul] at c
  exact rescale (pos_ne j) (signed_ne a b) hx hy
    (by rw [←inv_div];exact hij.inv) (by rw [←inv_div];exact hab.inv) c

lemma left_force {χ ψ:Quad F} {x y:F} (hχ:Cuts x χ) (hy:y≠0) (cy:Cover m 1 y)
    (h:Orthogonal hm hl 1 (signZ hm hl (χ,ψ))) : H x y≠1:=by
  intro he
  obtain ⟨ρ,hρ⟩:=cuts_exists hy
  apply ReciprocalSums.TameSymbols.cup_obstruction hχ hρ (RingHom.id F) he
  exact decode_zero (actual_test hm hl h ((cover_iff_trivial hm hl cuts_one hρ).mp cy))
    (left_read hm hl χ ψ ρ)

lemma right_force {χ ψ:Quad F} {x y:F} (hψ:Cuts x ψ) (hy:y≠0) (cy:Cover m y 1)
    (h:Orthogonal hm hl 1 (signZ hm hl (χ,ψ))) : H x y≠1:=by
  intro he
  obtain ⟨ρ,hρ⟩:=cuts_exists hy
  apply ReciprocalSums.TameSymbols.cup_obstruction hψ hρ (RingHom.id F) he
  exact decode_zero (actual_test hm hl h ((cover_iff_trivial hm hl hρ cuts_one).mp cy))
    (right_read hm hl χ ψ ρ)

/-- Orthogonality on every *actual* Kummer class implies membership at level two. -/
theorem first (h4:(1-m).valuation=4) {c:ZOne m} (hc:Killed 1 c)
    (h:Orthogonal hm hl 1 c) :
    ∃P:Geom m,ReciprocalSums.Selmer.boundary m P=c:=by
  have e:c+c=0:=by
    apply Subtype.ext
    funext g
    change c.val g+c.val g=0
    simpa only [pow_one,two_smul] using hc g
  obtain ⟨⟨χ,ψ⟩,rfl⟩:=signZ_recover hm hl c e
  obtain ⟨x,hx⟩:=character_surjective χ
  obtain ⟨y,hy⟩:=character_surjective ψ
  have hf:(5:F)≠0:=by norm_num
  have h₁:H x 5≠1:=left_force hm hl hx hf (right_cover h4 false true) h
  have h₂:H x (-1)≠1:=left_force hm hl hx (by simp) (right_cover h4 true false) h
  have h₃:H y 5≠1:=right_force hm hl hy hf (left_cover hm hl h4 true) h
  have hs:=three_covers hm hl hx.ne hy.ne h4 h₁ h₂ h₃
  obtain ⟨P,hP⟩:=(cover_iff_trivial hm hl hx hy).mp hs
  refine ⟨P,Subtype.ext (funext fun g=>?_)⟩
  change act m g P-P=geomTor hm hl (χ g) (ψ g)
  rw [hP,add_sub_cancel_left]

end ReciprocalSums.WeilPairing.Dyadic
end

/-! # Lifting the actual dyadic Kummer test
The reduction by two keeps a genuine μ_N splitting. When the first
entry has smaller order, trimming is by a coboundary; one must not
silently keep the larger coefficient group. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace ReciprocalSums.WeilPairing.Dyadic
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.Selmer ReciprocalSums.WeilPairing.Descent Filter
open scoped Classical Topology

local notation "F" => ℚ_[2]
variable {m:F} (hm:m≠0) (hl:m≠1)
variable {n:ℕ} {c d:ZOne m} {P Q:Geom m}


lemma killed_iff : Killed n c ↔ ((2:ℕ)^n) • c=0:=by
  constructor
  · intro h
    exact Subtype.ext (funext h)
  intro h g
  exact congrFun (congrArg Subtype.val h) g

lemma stable_iff : Stable n P ↔ Killed n (ReciprocalSums.Selmer.boundary m P):=by
  rw [killed_iff,← map_nsmul]
  constructor
  · intro h
    apply Subtype.ext
    funext g
    exact sub_eq_zero.mpr (h g)
  intro h g
  exact sub_eq_zero.mp (congrFun (congrArg Subtype.val h) g)

lemma pushed (hp:Stable n P) (g h:Γ F) :
    ((2:ℕ)^n) • act m g (act m h P-P)=0:=by
  change ((2:ℕ)^n) • actHom m g (act m h P-P)=0
  rw [←map_nsmul, show ((2:ℕ)^n) • (act m h P-P)=0 from stable_iff.mp hp h,map_zero]

include hm hl in
lemma divide (P:Geom m) (n:ℕ) : ∃Q:Geom m, ((2:ℕ)^n) • Q=P:=by
  induction n with
  | zero=>exact ⟨P,by rw [pow_zero,one_smul]⟩
  | succ n ih=>
    obtain ⟨Q,hQ⟩:=ih
    obtain ⟨R,hR⟩:=geometric_half hm hl Q
    exact ⟨R,by rw [pow_succ,mul_smul,two_smul,hR,hQ]⟩

lemma shifted (hp:Stable n (P+P)) : Stable (n+1) P:=by
  intro g
  rw [pow_succ,mul_smul,two_smul]
  exact hp g

lemma halved (hc:Killed (n+1) c) : Killed n ((2:ℕ) • c):=by
  rw [killed_iff,←mul_smul,←pow_succ]
  exact killed_iff.mp hc

lemma double_test (hc:Killed (n+1) c) (h:Orthogonal hm hl (n+1) c) :
    Orthogonal hm hl n ((2:ℕ) • c):=by
  intro P hp
  obtain ⟨R,rfl⟩:=geometric_half hm hl P
  have hr:=shifted hp
  obtain ⟨b,hb,he⟩:=h R hr
  refine ⟨fun g=>b g^2,fun g=>(hb g).mono fun j e=>congrArg (fun z:(Ω F)ˣ=>z^2) e,
    fun g hg=>⟨?_,fun j hj=>?_⟩⟩
  · rw [←pow_mul,←pow_succ']
    exact (he g hg).1
  · change pairing hm hl n ((2:ℕ) • c.val g) (act m g (act m j (R+R)-(R+R)))=_
    have ew:= (he g hg).2 j hj
    dsimp only at ew
    rw [two_smul,act_add,show act m j R+act m j R-(R+R)=
      (act m j R-R)+(act m j R-R) by abel,act_add,
      commute hm hl (hc g) (pushed hr g j),ew,d_pow]

lemma bottom_test (hc:Killed (n+1) c) (h:Orthogonal hm hl (n+1) c) :
    Orthogonal hm hl 1 (((2:ℕ)^n) • c):=by
  induction n generalizing c with
  | zero=>simpa only [pow_zero,one_smul] using h
  | succ n ih=>
    rw [pow_succ 2 n,mul_smul]
    exact ih (halved hc) (double_test hm hl hc h)

lemma subtract_kummer (hc:Killed n c) (h:Orthogonal hm hl n c) (hp:Stable n P) :
    Orthogonal hm hl n (c-ReciprocalSums.Selmer.boundary m P):=by
  intro Q hq
  obtain ⟨b,hb,eb⟩:=h Q hq
  obtain ⟨t,ht,et,vt⟩:=relative_cup hm hl n ⊤ P Q (fun g _=>hp g) (fun g _=>hq g)
  refine ⟨fun g=>b g/t g,?_,fun g hg=>⟨?_,fun j hj=>?_⟩⟩
  · intro g
    filter_upwards [hb g,ht g] with j ej hj
    rw [ej,hj]
  · rw [div_pow,(eb g hg).1,et g hg,div_one]
  · let u:=c.val g
    let v:=act m g P-P
    let w:=act m g (act m j Q-Q)
    have hv:((2:ℕ)^n) • v=0:=stable_iff.mp hp g
    have hd:((2:ℕ)^n) • (u-v)=0:=by rw [smul_sub,show ((2:ℕ)^n) • u=0 from hc g,hv,sub_self]
    change pairing hm hl n (u-v) w=_
    rw [d_div,eq_div_iff_mul_eq',←(eb g hg).2 j hj]
    have hx:pairing hm hl n v w=Descent.boundary t g j:=vt g hg j hj
    rw [←hx,←bi_left hm hl hd hv (pushed hq g j),sub_add_cancel]

lemma shorter_pair (hc:((2:ℕ)^n) • P=0) (Q:Geom m):
    pairing hm hl (n+1) P Q=pairing hm hl n P (Q+Q):=by
  cases n with
  | zero=>
    rw [pow_zero,one_smul] at hc
    subst P
    rw [pairing_flip,initial]
    have he:pairing hm hl 1 Q 0=1:=congrArg Additive.toMul ((native hm hl).at_null 2 Q)
    rw [he,inv_one]
  | succ n=>
    rw [pairing_flip,pairing_flip hm hl (n+1)]
    congr 1
    unfold pairing
    rw [pow_succ 2 (n+1)]
    exact congrArg Additive.toMul ((native hm hl).lower (dyadic_even n) hc Q)

lemma trim_test (hc:Killed n c) (h:Orthogonal hm hl (n+1) c) : Orthogonal hm hl n c:=by
  intro Q hq
  obtain ⟨P,rfl⟩:=geometric_half hm hl Q
  apply trim (H:=(⊤:Subgroup (Γ F))) (by simp) (pow_pos (by decide) n)
  · exact fun g _ j _=>root hm hl (hc g) (pushed hq g j)
  have e:=h P (shifted hq)
  unfold Tested at e
  rw [pow_succ] at e
  have ht (g j:Γ F):pairing hm hl (n+1) (c.val g) (act m g (act m j P-P))=
      pairing hm hl n (c.val g) (act m g (act m j (P+P)-(P+P))):=by
    rw [shorter_pair hm hl (hc g),act_add,show act m j P+act m j P-(P+P)=
      (act m j P-P)+(act m j P-P) by abel,act_add]
  simpa only [ht] using e

/-- Full implication on every level; no assumption on the size of the
local cohomology group or existence of its duality pairing. -/
theorem sufficient (h4:(1-m).valuation=4) (hc:Killed n c) (h:Orthogonal hm hl n c) :
    ∃P:Geom m,ReciprocalSums.Selmer.boundary m P=c:=by
  induction n generalizing c with
  | zero=>
    have e:=killed_iff.mp hc
    rw [pow_zero,one_smul] at e
    exact ⟨0,by rw [map_zero,e]⟩
  | succ n ih=>
    have h₁:Killed 1 (((2:ℕ)^n) • c):=by
      rw [killed_iff,pow_one,←mul_smul,←pow_succ']
      exact killed_iff.mp hc
    obtain ⟨P,hP⟩:=first hm hl h4 h₁ (bottom_test hm hl hc h)
    obtain ⟨Q,hQ⟩:=divide hm hl P n
    have e:((2:ℕ)^n) • ReciprocalSums.Selmer.boundary m Q=((2:ℕ)^n) • c:=by
      rw [←map_nsmul,hQ,hP]
    have hd:Killed n (c-ReciprocalSums.Selmer.boundary m Q):=by
      rw [killed_iff,smul_sub,e,sub_self]
    have hq:Stable (n+1) Q:=by
      rw [stable_iff,killed_iff,pow_succ',mul_smul,e,←mul_smul,←pow_succ']
      exact killed_iff.mp hc
    obtain ⟨R,hR⟩:=ih hd (trim_test hm hl hd (subtract_kummer hm hl hc h hq))
    exact ⟨R+Q,by rw [map_add,hR,sub_add_cancel]⟩

theorem exact_test (h4:(1-m).valuation=4) (hc:Killed n c) :
    Orthogonal hm hl n c ↔ ∃P:Geom m,ReciprocalSums.Selmer.boundary m P=c:=by
  refine ⟨sufficient hm hl h4 hc,?_⟩
  rintro ⟨P,rfl⟩ Q hq
  obtain ⟨b,hb,he,ht⟩:=relative_cup hm hl n ⊤ P Q
    (fun g _=>stable_iff.mpr hc g) (fun g _=>hq g)
  exact ⟨b,hb,fun g hg=>⟨he g hg,ht g hg⟩⟩

end ReciprocalSums.WeilPairing.Dyadic
end
