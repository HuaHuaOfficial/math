import DotsCTSection
import DotsCTWeave

/-!
# The ordinary line at the actual dyadic place

The logarithm of a small algebraic point belongs to the same finite
extension.  Conversely each small algebraic element is the logarithm
of a unique small algebraic point, equivariantly under the *absolute*
Galois group. Arbitrary finite unramified address tables are allowed;
no assumption that the Frobenius acts transitively on their labels.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace DotsCT.LocalTwo.Unram.Generator
open DotsCurve DotsCurve.Center.Receiver Tube AstraSelmer
open Filter WeierstrassCurve
open scoped Classical Topology
local notation "C" => ℂ_[2]
local notation "A" => PadicAlgCl 2
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
variable {g:G} {ε m:ℚ} {K:ℕ}
variable {Z:Points (m:C)→+C}

theorem log_algebraic (hZ:NormalLog (m:=m) Z)
    {P:Geom (m:k)} (hp:thin m P) :
    ∃x:A,evaluate2 x=Z (local_view m P) := by
  obtain ⟨S,hS,Q,rfl⟩:=over_finite P
  unfold thin at hp
  rw [hold_eq] at hp ⊢
  obtain ⟨u,hu⟩:=log_mem (field_closed S) hZ (map_ratCast _ m) Q
    ⟨hp.1,hp.2.trans (by norm_num)⟩
  exact ⟨u.val,hu⟩

theorem log_exp (s:Sample K ε m) (hZ:NormalLog (m:=m) Z)
    {x:A} (hx:‖evaluate2 x‖≤1/2) :
    ∃!P:Geom (m:k),thin m P ∧ Z (local_view m P)=evaluate2 x := by
  let S:=IntermediateField.adjoin k ({x}:Set A)
  let x':S:=⟨x,IntermediateField.subset_adjoin k _ (by simp)⟩
  have hS:FiniteDimensional k S:=by unfold S;infer_instance
  obtain ⟨Q,⟨hQ,e⟩,_⟩:=exp_full s hZ (field_closed S) (map_ratCast _ m)
    (show evaluate2 x∈inside (evaluate2.comp S.val.toRingHom) (1/2) from ⟨⟨x',rfl⟩,hx⟩)
  have hQ':thin m (hold S m Q):=by unfold thin;rw [hold_eq];exact hQ
  have e':Z (local_view m (hold S m Q))=evaluate2 x:=by rw [hold_eq];exact e
  exact ⟨hold S m Q,⟨hQ',e'⟩,fun _ h=>thin_unique s hZ h.1 hQ' (h.2.trans e'.symm)⟩

def germ (m:ℚ) : Geom (m:k)→A
  | .zero => 0
  | .some X Y _ => -(X-1)/(Y-(X-1))

theorem germ_local (P:Geom (m:k)) : spot (local_view m P)=evaluate2 (germ m P) := by
  cases P with
  | zero => exact (map_zero _).symm
  | some x y h =>
    change -(evaluate2 x-1)/(evaluate2 y-(evaluate2 x-1))=
      evaluate2 (-(x-1)/(y-(x-1)))
    simp only [map_div₀,map_neg,map_sub,map_one]

theorem germ_action (σ:G) (P:Geom (m:k)) :
    germ m (act (m:k) σ P)=σ (germ m P) := by
  cases P with
  | zero => exact (map_zero _).symm
  | some x y h =>
    change -(σ x-1)/(σ y-(σ x-1))=σ (-(x-1)/(y-(x-1)))
    simp only [map_div₀,map_neg,map_sub,map_one]

theorem log_action (hZ:NormalLog (m:=m) Z) {P:Geom (m:k)}
    (hp:thin m P) {x:A} (hx:evaluate2 x=Z (local_view m P)) (σ:G) :
    evaluate2 (σ x)=Z (local_view m (act (m:k) σ P)) := by
  have hσ:=thin_move σ hp
  refine tendsto_nhds_unique ?_ (hZ _ ⟨hσ.1,hσ.2.trans (by norm_num)⟩).1
  have h:= (hZ _ ⟨hp.1,hp.2.trans (by norm_num)⟩).1
  rw [←hx,tendsto_iff_norm_sub_tendsto_zero] at h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine h.congr' (Eventually.of_forall fun n=>?_)
  have hn:(2:ℕ)^n • act (m:k) σ P = act (m:k) σ ((2:ℕ)^n • P) :=
    (map_nsmul (actHom (m:k) σ) ((2:ℕ)^n) P).symm
  simp only [sectionAt,←map_nsmul,hn,germ_local,germ_action]
  have he:=gal_norm σ (germ m ((2:ℕ)^n • P)/(2:A)^n-x)
  simp only [map_sub,map_div₀,map_pow,map_ofNat] at he
  exact he.symm

variable {B:Type} [AddCommGroup B]
variable {t:G→*Multiplicative B} {V:B→Geom (m:k)}

theorem log_field (hZ:NormalLog (m:=m) Z) (hv:Shift t V) (hp:∀i,thin m (V i))
    (hi:∀σ∈inertia,t σ=1) :
    ∃X:B→L,(∀i,toC (X i)=Z (local_view m (V i))) ∧
      ∀σ:G,∀i,run σ (X i)=X (i+(t σ).toAdd) := by
  choose x hx using fun i=>log_algebraic hZ (hp i)
  have hh (σ:G) (i:B):σ (x i)=x (i+(t σ).toAdd) := by
    apply evaluate2.injective
    rw [log_action hZ (hp i) (hx i),hv,hx]
  have hm (i:B):x i∈L := in_L.mpr (fun σ hσ=>by
    rw [hh,hi σ hσ,toAdd_one,add_zero])
  exact ⟨fun i=>⟨x i,hm i⟩,hx,fun σ i=>Subtype.ext (hh σ i)⟩

theorem weave_norm (n:ℕ) {x:L} (hx:Normal g (2^n) x)
    (d:B) (c:B→k) {r:ℝ} (hr:0≤r) :
    (∀i,‖toC (weave g x (2^n) d c i)‖≤r) ↔ ∀i,‖c i‖≤r := by
  constructor
  · intro h i
    have e:=(cluster_iff n hx (fun j=>c (i-j•d)) hr).mp (h i) 0 (by positivity)
    simpa using e
  intro h i
  exact (cluster_iff n hx (fun j=>c (i-j•d)) hr).mpr fun j _=>h _

def Encodes (g:G) (x:L) (n:ℕ) (t:G→*Multiplicative B)
    (Z:Points (m:C)→+C) (V:B→Geom (m:k)) (c:B→k) : Prop :=
  ∀i,toC (weave g x (2^n) (t g).toAdd c i)=Z (local_view m (V i))

theorem decode (hg:cyclo 2 g) (n:ℕ) {x:L} (hx:Normal g (2^n) x)
    (hi:∀σ∈inertia,t σ=1) (hd:(2:ℕ)^n•(t g).toAdd=0)
    (hZ:NormalLog (m:=m) Z) (hv:Shift t V) (hp:∀i,thin m (V i)) :
    ∃!c:B→k,Encodes (m:=m) g x n t Z V c := by
  obtain ⟨X,he,hx'⟩:=log_field hZ hv hp hi
  obtain ⟨c,hc,u⟩:=represent hg n hx hd X (hx' g)
  refine ⟨c,fun i=>by rw [←hc,he],?_⟩
  intro c' hc'
  apply u
  funext i
  exact toC.injective ((he i).trans (hc' i).symm)

theorem encode (s:Sample K ε m) (hg:cyclo 2 g) (n:ℕ) {x:L} (hx:Normal g (2^n) x)
    (ht:IsLocallyConstant t) (hi:∀σ∈inertia,t σ=1) (hd:(2:ℕ)^n•(t g).toAdd=0)
    (hZ:NormalLog (m:=m) Z) (c:B→k) (hc:∀i,‖c i‖≤1/2) :
    ∃!V:B→Geom (m:k),Shift t V ∧ (∀i,thin m (V i)) ∧ Encodes (m:=m) g x n t Z V c := by
  let X:=weave g x (2^n) (t g).toAdd c
  have eq:∀σ:G,∀i,run σ (X i)=X (i+(t σ).toAdd):=
    weave_law hg (by positivity) hx.fixed t ht hi hd c
  have hx':∀i,‖toC (X i)‖≤1/2:=(weave_norm n hx _ _ (by norm_num)).mpr hc
  choose V hp he using fun i=>(log_exp s hZ (x:=(X i).val) (hx' i)).exists
  have hV:Shift t V := by
    intro σ i
    refine thin_unique s hZ (thin_move σ (hp i)) (hp _) ?_
    have u:=log_action hZ (hp i) (x:=(X i).val) (he i).symm σ
    rw [←u,he]
    exact congrArg toC (eq σ i)
  refine ⟨V,⟨hV,hp,fun i=>(he i).symm⟩,?_⟩
  rintro Y ⟨_,hy,ey⟩
  exact funext fun i=>thin_unique s hZ (hy i) (hp i) ((ey i).symm.trans (he i).symm)

theorem Encodes.precision {n:ℕ} {x:L} (hx:Normal g (2^n) x) {c:B→k}
    (e:Encodes (m:=m) g x n t Z V c) {r:ℝ} (hr:0≤r) :
    (∀i,‖Z (local_view m (V i))‖≤r) ↔ ∀i,‖c i‖≤r := by
  rw [← weave_norm n hx (t g).toAdd c hr]
  exact forall_congr' fun i=>by rw [e i]

theorem Encodes.small {n:ℕ} {x:L} (hx:Normal g (2^n) x) {c:B→k}
    (e:Encodes (m:=m) g x n t Z V c)
    (hZ:NormalLog (m:=m) Z) (hp:∀i,thin m (V i)) :
    ∀i,‖c i‖≤1/2 :=
  (e.precision hx (by norm_num)).mp fun i=> (small_isometry hZ (hp i)).1.le.trans (hp i).2

end DotsCT.LocalTwo.Unram.Generator
#print axioms DotsCT.LocalTwo.Unram.Generator.log_algebraic
#print axioms DotsCT.LocalTwo.Unram.Generator.log_exp
#print axioms DotsCT.LocalTwo.Unram.Generator.log_action
#print axioms DotsCT.LocalTwo.Unram.Generator.decode
#print axioms DotsCT.LocalTwo.Unram.Generator.encode
#print axioms DotsCT.LocalTwo.Unram.Generator.Encodes.precision
#print axioms DotsCT.LocalTwo.Unram.Generator.Encodes.small
end

/-!
# One ordinary functional, compatible with geometric corestriction

The coarsening is the actual pile over the address.  The precision
sandwich never cancels the multiplier over the integral ring.  Its
characteristic-zero central value is shown separately.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace DotsCT.LocalTwo.Unram.Generator
open DotsCurve DotsCurve.Center.Receiver Tube AstraSelmer
open Filter WeierstrassCurve
open scoped Classical Topology
local notation "C" => ℂ_[2]
local notation "A" => PadicAlgCl 2
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
variable {g:G} {ε m:ℚ} {K:ℕ}
variable {Z:Points (m:C)→+C}


open CM.AxisPair
variable {B D:Type} [AddCommGroup B] [AddCommGroup D]
variable {t:G→*Multiplicative B} {V:B→Geom (m:k)}

def Billed (g:G) (x:L) (n:ℕ) (t:G→*Multiplicative B)
    (Z:Points (m:C)→+C) (V:B→Geom (m:k)) (c:B→k) : Prop :=
  Encodes (m:=m) g x n t Z (mark g ∘ V) c

theorem billboard (s:Sample K ε m) (hg:cyclo 2 g) (n:ℕ) {x:L} (hx:Normal g (2^n) x)
    (hi:∀σ∈inertia,t σ=1) (hd:(2:ℕ)^n•(t g).toAdd=0)
    (hZ:NormalLog (m:=m) Z) (hv:Shift t V) :
    ∃!c:B→k,Billed (m:=m) g x n t Z V c := by
  refine decode hg n hx hi hd hZ (shifted_mark g hv) ?_
  intro i
  apply small_mark s hg
  intro σ hσ
  simpa only [hi σ hσ,toAdd_one,add_zero] using hv σ i

theorem Billed.digits (s:Sample K ε m) (hg:cyclo 2 g) {n:ℕ} {x:L}
    (hx:Normal g (2^n) x) (hi:∀σ∈inertia,t σ=1)
    (hZ:NormalLog (m:=m) Z) (hv:Shift t V) {c:B→k} (e:Billed (m:=m) g x n t Z V c) (a:ℕ) :
    let Good:=∀i,‖c i‖≤(1/2:ℝ)^a*(1/2)
    (Divided t V a → Good) ∧ (Good → Divided t (mark g ∘ V) a) := by
  intro Good
  have he:=Encodes.precision hx (show Encodes (m:=m) g x n t Z (mark g ∘ V) c from e)
    (r:=(1/2:ℝ)^a*(1/2)) (by positivity)
  have hh:=divided_mark (n:=a) s hZ hg hv hi
  exact ⟨fun h=>he.mp (hh.1 h),fun h=>hh.2 (he.mpr h)⟩

def plant (m:ℚ) (g:G) : Geom (m:k) →+ Geom (m:k) where
  toFun := mark g
  map_zero' := by
    have h:act (m:k) g 0=0:=map_zero (actHom (m:k) g)
    simp only [mark,h,zero_add,smul_zero]
  map_add' P Q := by simp only [mark,act_add,smul_add]; abel

def billScan (m:ℚ) (Z:Points (m:C)→+C) (g:G) : Geom (m:k)→+C :=
  (Z.comp (local_view m)).comp (plant m g)

variable [Fintype B]
theorem Billed.down {v:ℕ→L} (hv:Compatible g v) {b n:ℕ} (hn:b≤n)
    (π:B→+D) (t':G→*Multiplicative D) (hd:(2:ℕ)^b•(t' g).toAdd=0)
    (ht:π (t g).toAdd=(t' g).toAdd) {c:B→k} (e:Billed (m:=m) g (v n) n t Z V c) :
    Billed (m:=m) g (v b) b t' Z (Integral.pile π V) (Integral.pile π c) := by
  intro j
  change toC (weave g (v b) (2^b) (t' g).toAdd (Integral.pile π c) j) =
    billScan m Z g (Integral.pile π V j)
  rw [←ht,←pile_down hv hn π _ (by rw [ht];exact hd)]
  have he (i:B) : toC (weave g (v n) (2^n) (t g).toAdd c i)=billScan m Z g (V i) := e i
  simp only [Integral.pile,map_sum,apply_ite toC,apply_ite (billScan m Z g),map_zero,he]

theorem Billed.total {v:ℕ→L} (hv:Compatible g v) {n:ℕ}
    (hs:Shift t V) {c:B→k} (e:Billed (m:=m) g (v n) n t Z V c) :
    toC (algebraMap k L (∑i,c i)) = 16 * Z (local_view m (∑i,V i)) := by
  have h (σ:G) : act (m:k) σ (∑i,V i)=∑i,V i := by
    change actHom (m:k) σ _=_
    rw [map_sum]
    exact (Finset.sum_congr rfl (fun i _=>hs σ i)).trans
      (Equiv.sum_comp (Equiv.addRight (t σ).toAdd) V)
  have he (i:B) : toC (weave g (v n) (2^n) (t g).toAdd c i)=billScan m Z g (V i) := e i
  rw [←weave_total hv n (t g).toAdd c,map_sum]
  simp only [he]
  rw [←map_sum]
  change Z (local_view m (mark g (∑i,V i)))=_
  unfold mark
  rw [h,h,map_nsmul,map_nsmul,nsmul_eq_mul,Nat.cast_ofNat]
  simp only [map_add]
  ring

end DotsCT.LocalTwo.Unram.Generator
#print axioms DotsCT.LocalTwo.Unram.Generator.billboard
#print axioms DotsCT.LocalTwo.Unram.Generator.Billed.digits
#print axioms DotsCT.LocalTwo.Unram.Generator.Billed.down
#print axioms DotsCT.LocalTwo.Unram.Generator.Billed.total
end