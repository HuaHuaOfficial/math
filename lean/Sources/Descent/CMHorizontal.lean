import ReceiverCMRoots
import ReceiverPeriods
import ReceiverAtTwo
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Data.Set.Card

/-! Actual CM cycle, orientations included.
Write J for the conjugate dyadic ideal and W for its opposite.
At I the two markings run through JI/2I and WI/2I, respectively.
The map 2 : C/I → C/JI takes the second to the second because
WJI=2I. After h steps multiplication by the principal generator
of J^h identifies *both* markings; no S3 permutation is suppressed. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM
open AstraQuadraticOrder Ideal
open scoped Classical nonZeroDivisors

def Chart.pair {G : AddSubgroup ℂ} (C : Chart G) : PeriodPair where
  ω₁ := C.w*C.z
  ω₂ := C.w
  indep := by
    rw [linearIndependent_fin2]
    refine ⟨C.nw,?_⟩
    intro r
    change r • C.w ≠ C.w*C.z
    rw [Complex.real_smul,mul_comm (r:ℂ)]
    intro e
    exact C.z.im_pos.ne ((Complex.ofReal_im r).symm.trans
      (congrArg Complex.im (mul_left_cancel₀ C.nw e)))

theorem Chart.pair_mem {G : AddSubgroup ℂ} (C : Chart G) (z : ℂ) :
    z ∈ C.pair.lattice ↔ z ∈ G := by
  rw [PeriodPair.mem_lattice,C.mem]
  apply exists_congr
  intro a
  apply exists_congr
  intro b
  have he : a*C.pair.ω₁+b*C.pair.ω₂=C.w*(a*(C.z:ℂ)+b) := by
    dsimp [Chart.pair];ring
  rw [he,eq_comm]

namespace Lambda

theorem two_el {α : Type} [Zero α] {s : Set α} (h : s.ncard=2) (h₀ : 0 ∈ s) :
    ∃ y : α, y ≠ 0 ∧ s={0,y} := by
  obtain ⟨a,b,h₁,rfl⟩ := Set.ncard_eq_two.mp h
  rcases Set.mem_insert_iff.mp h₀ with ha|hb
  · subst a
    exact ⟨b,h₁.symm,rfl⟩
  · obtain rfl := Set.mem_singleton_iff.mp hb
    exact ⟨a,h₁,Set.pair_comm _ _⟩

variable {A : Type} [CommRing A] {p N : ℕ} {f : Form p N} (o : Oriented A f)

theorem mem_scale (y : A) (hy : y ≠ 0) (I : Ideal A) (z : ℂ) :
    o.i y * z ∈ lattice o (span {y} * I) ↔ z∈lattice o I := by
  constructor
  · rintro ⟨a,ha,he⟩
    obtain ⟨b,hb,rfl⟩ := mem_span_singleton_mul.mp ha
    have hn : o.i y ≠ 0 := fun h => hy (o.inj (h.trans (map_zero _).symm))
    change o.i (y*b) = o.i y * z at he
    rw [map_mul] at he
    exact ⟨b,hb,mul_left_cancel₀ hn he⟩
  · rintro ⟨b,hb,rfl⟩
    exact ⟨y*b,mem_span_singleton_mul.mpr ⟨b,hb,rfl⟩,map_mul o.i y b⟩

theorem mono {I J : Ideal A} (h : I ≤ J) : lattice o I ≤ lattice o J := by
  rintro _ ⟨a,ha,rfl⟩
  exact ⟨a,h ha,rfl⟩

theorem inf {I J : Ideal A} {x : ℂ} (h : x∈lattice o I) (g : x∈lattice o J) :
    x∈lattice o (I⊓J) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,he⟩ := g
  have hh : b=a := o.inj he
  subst b
  exact ⟨a,⟨ha,hb⟩,rfl⟩

theorem pullback (I J W : Ideal A) (h : J⊔W=⊤) :
    I*J ⊓ I*W ≤ I*(J*W) := by
  obtain ⟨x,hx,y,hy,hxy⟩ := (Ideal.isCoprime_iff_sup_eq.mpr h).exists
  rintro z ⟨hz,hz'⟩
  rw [show z=z*x+z*y by rw [←mul_add,hxy,mul_one]]
  apply add_mem
  · rw [mul_comm J,←mul_assoc]
    exact Ideal.mul_mem_mul hz' hx
  · rw [←mul_assoc]
    exact Ideal.mul_mem_mul hz hy

structure Axis (I J : Ideal A) (a : ℂ) : Prop where
  na : a ∉ lattice o I
  pre : ∀ z : ℂ, 2*z ∈ lattice o (I*J) ↔ z∈lattice o I ∨ z-a∈lattice o I

variable {o} {I J W : Ideal A} {a b : ℂ}

theorem Axis.two (h : Axis o I J a) : 2*a ∈ lattice o (I*J) :=
  (h.pre _).mpr (.inr (by simp))

theorem Axis.ta (h : Axis o I J a) : a+a ∈ lattice o I := by
  rw [←two_mul]
  exact mono o Ideal.mul_le_left h.two

theorem Axis.sep [CharZero A] (u : Axis o I J a) (v : Axis o I W b)
    (h : J⊔W=⊤) (hw : J*W=span {(2:A)}) : b-a ∉ lattice o I := by
  intro he
  have hb := (u.pre b).mpr (.inr he)
  have hx := mono o (pullback I J W h) (inf o hb v.two)
  rw [hw,mul_comm I,← show o.i 2=2 by rw [map_ofNat], mem_scale o 2 (by norm_num)] at hx
  exact v.na hx

variable [IsDedekindDomain A] [CharZero A] [Ring.HasFiniteQuotients A]

omit [Ring.HasFiniteQuotients A] in
theorem two_cosets (B T : Ideal A) (hle : T ≤ B) (hb : 0 < absNorm B)
    (ht : absNorm T=2*absNorm B) :
    ∃ a ∈ B, a ∉ T ∧ ∀ x ∈ B, x∈T ∨ x-a∈T := by
  let Y := Submodule.map T.mkQ B
  have he : Nat.card Y = 2 := by
    apply Nat.eq_of_mul_eq_mul_right hb
    rw [← ht]
    rw [absNorm_eq_natCard,absNorm_eq_natCard]
    exact Submodule.card_quotient_mul_card_quotient B T hle
  obtain ⟨q,hq,h⟩ := two_el (s:=(Y:Set (A ⧸ T))) he Y.zero_mem
  have hv : q ∈ Y := by change q ∈ (Y:Set (A ⧸ T)); rw [h];simp
  obtain ⟨a,ha,hqa⟩ := hv
  have heq (z : A) : T.mkQ z = 0 ↔ z∈T := by
    rw [← LinearMap.mem_ker,T.ker_mkQ]
  refine ⟨a,ha,fun hh => hq (hqa.symm.trans ((heq a).mpr hh)),?_⟩
  intro x hx
  have hx' : T.mkQ x ∈ (Y:Set (A ⧸ T)) := ⟨x,hx,rfl⟩
  rw [h,Set.mem_insert_iff,Set.mem_singleton_iff] at hx'
  exact hx'.imp (heq x).mp (fun hh => (heq (x-a)).mp (by rw [map_sub,hh,hqa,sub_self]))

variable (o)
theorem axis (I : (Ideal A)⁰) (J W : Ideal A) (hj : absNorm J=2) (hw : absNorm W=2)
    (he : J*W=span {(2:A)}) : ∃ a, Axis o I.val J a := by
  have ht : span {(2:A)}*I.val=I.val*J*W := by rw [mul_comm _ I.val,←he,mul_assoc]
  have hw' : 0 < absNorm (I.val*J) := by
    rw [map_mul,hj];exact Nat.mul_pos (absNorm_pos_of_nonZeroDivisors I) (by decide)
  obtain ⟨a,ha,hn,h⟩ := two_cosets (I.val*J) (span {(2:A)}*I.val)
    (by rw [ht];exact Ideal.mul_le_left) hw' (by rw [ht,map_mul,hw,mul_comm])
  have h₂ (a : A) : o.i a / 2 ∈ lattice o I.val ↔ a∈span {(2:A)}*I.val := by
    rw [←mem_scale o 2 (by norm_num),map_ofNat,mul_div_cancel₀ _ (by norm_num : (2:ℂ)≠0)]
    constructor
    · rintro ⟨b,hb,hba⟩
      rw [← o.inj hba]
      exact hb
    · exact fun hh => ⟨a,hh,rfl⟩
  refine ⟨o.i a/2,fun he => hn ((h₂ a).mp he),?_⟩
  intro z
  constructor
  · rintro ⟨x,hx,hz⟩
    change o.i x=2*z at hz
    have hu : z=o.i x/2 := by rw [hz,mul_div_cancel_left₀ _ (by norm_num : (2:ℂ)≠0)]
    rw [hu]
    rcases h x hx with h₁|h₁
    · exact .inl ((h₂ x).mpr h₁)
    · right
      rw [← sub_div,←map_sub]
      exact (h₂ (x-a)).mpr h₁
  · have hl : ∀ y∈lattice o I.val, 2*y∈lattice o (I.val*J) := by
      intro y hy
      apply mono o (show span {(2:A)}*I.val≤I.val*J by rw [ht];exact Ideal.mul_le_left)
      rw [←show o.i 2=2 by rw [map_ofNat],mem_scale o 2 (by norm_num)]
      exact hy
    rintro (h₁|h₁)
    · exact hl _ h₁
    · have hh := hl _ h₁
      rw [mul_sub,mul_div_cancel₀ _ (by norm_num : (2:ℂ)≠0)] at hh
      have hf : o.i a ∈ lattice o (I.val*J) := ⟨a,ha,rfl⟩
      simpa only [sub_add_cancel] using (lattice o (I.val*J)).add_mem hh hf

variable [Fact p.Prime]

def lat (I : (Ideal A)⁰) := (Classical.choice (ideal_chart o I)).pair

omit [CharZero A] in
theorem lat_iff (I : (Ideal A)⁰) (z : ℂ) : z ∈ (lat o I).lattice ↔ z ∈ lattice o I.val :=
  Chart.pair_mem _ _

variable {o}

theorem mk_mark {T : (Ideal A)⁰} (u : Axis o T.val J a) (v : Axis o T.val W b)
    (hj : J⊔W=⊤) (hw : J*W=span {(2:A)}) : WP.Mark (lat o T) a b := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [lat_iff];exact u.na
  · rw [lat_iff];exact u.ta
  · rw [lat_iff];exact v.na
  · rw [lat_iff];exact v.ta
  · rw [lat_iff];exact u.sep v hj hw

theorem forward {T J : (Ideal A)⁰} (u : Axis o T.val J.val a) :
    WP.Cover (lat o T) (lat o (T*J)) 2 a := by
  refine ⟨by norm_num,by rw [lat_iff];exact u.na,by rw [lat_iff];exact u.ta,?_⟩
  intro z
  simp only [lat_iff]
  exact u.pre z

theorem next {T J : (Ideal A)⁰} {a' b' : ℂ}
    (u : Axis o T.val J.val a) (v : Axis o T.val W b)
    (u' : Axis o (T*J).val J.val a') (v' : Axis o (T*J).val W b')
    (hj : J.val⊔W=⊤) (hw : J.val*W=span {(2:A)}) :
    WP.Link (WP.tr (WP.lam (lat o T) a b)) (WP.tr (WP.lam (lat o (T*J)) a' b')) := by
  have h₂ : 2*(2*b)∈lattice o ((T*J).val*W) := by
    change 2*(2*b)∈lattice o (T.val * J.val * W)
    rw [mul_assoc T.val,hw,mul_comm T.val,←show o.i 2=2 by rw [map_ofNat],mem_scale o 2 (by norm_num)]
    rw [map_ofNat,two_mul]
    exact v.ta
  have hn : 2*b∉lattice o (T*J).val := by
    intro he
    exact ((u.pre b).mp he).elim v.na (u.sep v hj hw)
  have he := ((v'.pre (2*b)).mp h₂).resolve_left hn
  have hh := WP.eq_of_period (lat o (T*J)) ((lat_iff o _ _).mpr he)
  have ma : WP.Mark (lat o (T*J)) a' (2*b) := by
    refine ⟨(lat_iff o _ _).not.mpr u'.na,(lat_iff o _ _).mpr u'.ta,
      (lat_iff o _ _).not.mpr hn,?_,?_⟩
    · rw [lat_iff,←two_mul]
      exact mono o Ideal.mul_le_left h₂
    · rw [lat_iff]
      intro hh'
      apply u'.sep v' hj hw
      rw [show b'-a'=2*b-a'-(2*b-b') by ring]
      exact sub_mem hh' he
  simpa only [WP.lam,hh] using (forward u).link (mk_mark u v hj hw) ma

omit [IsDedekindDomain A] [CharZero A] [Ring.HasFiniteQuotients A] [Fact p.Prime] in
theorem Axis.scale {I K : Ideal A} {x : A} (u : Axis o I J a) (v : Axis o K J b)
    (hx : x ≠ 0) (he : K=span {x} * I) : o.i x * a - b ∈ lattice o K := by
  have hn : o.i x*a ∉ lattice o K := by rw [he,mem_scale o x hx];exact u.na
  refine Or.resolve_left ?_ hn
  rw [←v.pre,he,mul_assoc,mul_left_comm (2:ℂ),mem_scale o x hx]
  exact u.two

theorem again {T T' : (Ideal A)⁰} {a' b' : ℂ}
    (u : Axis o T.val J a) (v : Axis o T.val W b)
    (u' : Axis o T'.val J a') (v' : Axis o T'.val W b')
    (hj : J⊔W=⊤) (hw : J*W=span {(2:A)})
    {x : A} (hx : x ≠ 0) (he : T'.val=span {x}*T.val) :
    WP.lam (lat o T') a' b' = WP.lam (lat o T) a b := by
  have hm (z : ℂ) : o.i x*z∈(lat o T').lattice ↔ z∈(lat o T).lattice := by
    rw [lat_iff,lat_iff,he,mem_scale o x hx]
  have m := mk_mark u v hj hw
  have m' : WP.Mark (lat o T') (o.i x*a) (o.i x*b) := by
    refine ⟨(hm _).not.mpr m.na,?_,(hm _).not.mpr m.nb,?_,?_⟩
    · rw [←mul_add,hm];exact m.ta
    · rw [←mul_add,hm];exact m.tb
    · rw [←mul_sub,hm];exact m.sep
  have h₁ := WP.eq_of_period (lat o T') ((lat_iff o _ _).mpr (u.scale u' hx he))
  have h₂ := WP.eq_of_period (lat o T') ((lat_iff o _ _).mpr (v.scale v' hx he))
  have hn : o.i x≠0 := fun hh => hx (o.inj (hh.trans (map_zero _).symm))
  simpa only [WP.lam,h₁,h₂] using WP.similar_lam hn hm m m'

variable [Fintype (ClassGroup A)] [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
    {π : A →+* ZMod N} (S : DyadicAt p π) (o)

theorem turn (hm : p%8=7) (I : (Ideal A)⁰) :
    ∃ a b, Axis o I.val (dyadic (1-S.ω)) a ∧ Axis o I.val (dyadic S.ω) b ∧
      WP.Mark (lat o I) a b ∧ IsIntegral ℚ (WP.lam (lat o I) a b) := by
  let J := Dyadic.prime (1-S.ω)
  let W := dyadic S.ω
  let T := fun n : ℕ => I * J^n
  have hj : J.val⊔W=⊤ := (sup_comm _ _).trans (dyadic_sup _)
  have hw : J.val*W=span {(2:A)} :=
    (mul_comm _ _).trans (dyadic_mul (omega_even hm S.root S.half))
  obtain ⟨h₁,h₂⟩ := dyadic_norm (Fact.out : p.Prime) hm S.root S.half
  choose a ha using fun n => axis o (T n) J.val W h₂ h₁ hw
  choose b hb using fun n => axis o (T n) W J.val h₁ h₂ ((mul_comm _ _).trans hw)
  let f := fun n => WP.lam (lat o (T n)) (a n) (b n)
  have hn (n : ℕ) : WP.Link (WP.tr (f n)) (WP.tr (f (n+1))) := by
    have hT : T (n+1)=T n*J := by unfold T;rw [pow_succ,mul_assoc]
    unfold f
    rw [hT]
    exact next (ha n) (hb n) (hT ▸ ha (n+1)) (hT ▸ hb (n+1)) hj hw
  let d := Fintype.card (ClassGroup A)
  have hy : S.y≠0 :=
    right_ne_zero_of_mul (show S.α*S.y≠0 from by rw [S.norm];exact pow_ne_zero _ (by norm_num))
  have hi : T 0=I := by simp [T]
  have he : (T d).val=span {S.y}*(T 0).val := by
    rw [hi,mul_comm]
    change I.val * dyadic (1-S.ω)^d = _
    rw [S.dual]
  have hp : f d=f 0 := again (ha 0) (hb 0) (ha d) (hb d) hj hw hy he
  have h₀ := mk_mark (ha 0) (hb 0) hj hw
  have hc := WP.cycle_lam (f:=f) hn Fintype.card_pos hp h₀.nz h₀.no
  exact ⟨a 0,b 0,hi ▸ ha 0,hi ▸ hb 0,hi ▸ h₀,by unfold f at hc;rw [hi] at hc;exact hc⟩

end Lambda
end DotsCurve.Center.Receiver.CM

#print axioms DotsCurve.Center.Receiver.CM.Lambda.next
#print axioms DotsCurve.Center.Receiver.CM.Lambda.again
#print axioms DotsCurve.Center.Receiver.CM.Lambda.turn
