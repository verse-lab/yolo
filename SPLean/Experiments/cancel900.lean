

import Mathlib.Data.Int.Interval
import Mathlib.Tactic

import SPLean.Theories.WP1
import SPLean.Theories.Lang
import SPLean.Theories.ArraysFun


import Std.Data.TreeMap.Basic

section find_index

open Theories prim val trm



/- First we put simple triple lemmas into our hint data base
   Those lemmas tell how to symbolically advance basic language instructions -/

#hint_xapp triple_get
#hint_xapp triple_lt
#hint_xapp triple_sub
#hint_xapp triple_neq
#hint_xapp triple_arrayFun_length
#hint_xapp triple_harrayFun_get


namespace Lang

#eval tacticScriptRef.set (∅)
#eval tacticScriptRef.get

set_option hsimp.verify false
set_option hsimp.yolo true

set_option Elab.async false



elab "test_mode_init_current_position" : tactic => do
  let some decl ← Lean.Elab.Term.getDeclName? | throwError "error with lemma name"
  currentPositionInTacticScriptRef.modify (fun m => m.insert decl 0)

--variable (foo1 foo2 foo3 foo4 foo5 foo6 foo7 foo8 foo9 foo10 foo11 foo12 foo13 foo14 foo15 foo16 foo17 foo18 foo19 foo20 foo21 foo22 foo23 foo24 foo25 foo26 foo27 foo28 foo29 foo30 foo31 foo32 foo33 foo34 foo35 foo36 foo37 foo38 foo39 foo40 foo41 foo42 foo43 foo44 foo45 foo46 foo47 foo48 foo49 foo50 foo51 foo52 foo53 foo54 foo55 foo56 foo57 foo58 foo59 foo60 foo61 foo62 foo63 foo64 foo65 foo66 foo67 foo68 foo69 foo70 foo71 foo72 foo73 foo74 foo75 foo76 foo77 foo78 foo79 foo80 foo81 foo82 foo83 foo84 foo85 foo86 foo87 foo88 foo89 foo90 foo91 foo92 foo93 foo94 foo95 foo96 foo97 foo98 foo99 foo100 foo101 foo102 foo103 foo104 foo105 foo106 foo107 foo108 foo109 foo110 foo111 foo112 foo113 foo114 foo115 foo116 foo117 foo118 foo119 foo120 foo121 foo122 foo123 foo124 foo125 foo126 foo127 foo128 foo129 foo130 foo131 foo132 foo133 foo134 foo135 foo136 foo137 foo138 foo139 foo140 foo141 foo142 foo143 foo144 foo145 foo146 foo147 foo148 foo149 foo150 foo151 foo152 foo153 foo154 foo155 foo156 foo157 foo158 foo159 foo160 foo161 foo162 foo163 foo164 foo165 foo166 foo167 foo168 foo169 foo170 foo171 foo172 foo173 foo174 foo175 foo176 foo177 foo178 foo179 foo180 foo181 foo182 foo183 foo184 foo185 foo186 foo187 foo188 foo189 foo190 foo191 foo192 foo193 foo194 foo195 foo196 foo197 foo198 foo199 foo200 foo201 foo202 foo203 foo204 foo205 foo206 foo207 foo208 foo209 foo210 foo211 foo212 foo213 foo214 foo215 foo216 foo217 foo218 foo219 foo220 foo221 foo222 foo223 foo224 foo225 foo226 foo227 foo228 foo229 foo230 foo231 foo232 foo233 foo234 foo235 foo236 foo237 foo238 foo239 foo240 foo241 foo242 foo243 foo244 foo245 foo246 foo247 foo248 foo249 foo250 foo251 foo252 foo253 foo254 foo255 foo256 foo257 foo258 foo259 foo260 foo261 foo262 foo263 foo264 foo265 foo266 foo267 foo268 foo269 foo270 foo271 foo272 foo273 foo274 foo275 foo276 foo277 foo278 foo279 foo280 foo281 foo282 foo283 foo284 foo285 foo286 foo287 foo288 foo289 foo290 foo291 foo292 foo293 foo294 foo295 foo296 foo297 foo298 foo299 foo300 foo301 foo302 foo303 foo304 foo305 foo306 foo307 foo308 foo309 foo310 foo311 foo312 foo313 foo314 foo315 foo316 foo317 foo318 foo319 foo320 foo321 foo322 foo323 foo324 foo325 foo326 foo327 foo328 foo329 foo330 foo331 foo332 foo333 foo334 foo335 foo336 foo337 foo338 foo339 foo340 foo341 foo342 foo343 foo344 foo345 foo346 foo347 foo348 foo349 foo350 foo351 foo352 foo353 foo354 foo355 foo356 foo357 foo358 foo359 foo360 foo361 foo362 foo363 foo364 foo365 foo366 foo367 foo368 foo369 foo370 foo371 foo372 foo373 foo374 foo375 foo376 foo377 foo378 foo379 foo380 foo381 foo382 foo383 foo384 foo385 foo386 foo387 foo388 foo389 foo390 foo391 foo392 foo393 foo394 foo395 foo396 foo397 foo398 foo399 foo400 foo401 foo402 foo403 foo404 foo405 foo406 foo407 foo408 foo409 foo410 foo411 foo412 foo413 foo414 foo415 foo416 foo417 foo418 foo419 foo420 foo421 foo422 foo423 foo424 foo425 foo426 foo427 foo428 foo429 foo430 foo431 foo432 foo433 foo434 foo435 foo436 foo437 foo438 foo439 foo440 foo441 foo442 foo443 foo444 foo445 foo446 foo447 foo448 foo449 foo450 foo451 foo452 foo453 foo454 foo455 foo456 foo457 foo458 foo459 foo460 foo461 foo462 foo463 foo464 foo465 foo466 foo467 foo468 foo469 foo470 foo471 foo472 foo473 foo474 foo475 foo476 foo477 foo478 foo479 foo480 foo481 foo482 foo483 foo484 foo485 foo486 foo487 foo488 foo489 foo490 foo491 foo492 foo493 foo494 foo495 foo496 foo497 foo498 foo499 foo500 foo501 foo502 foo503 foo504 foo505 foo506 foo507 foo508 foo509 foo510 foo511 foo512 foo513 foo514 foo515 foo516 foo517 foo518 foo519 foo520 foo521 foo522 foo523 foo524 foo525 foo526 foo527 foo528 foo529 foo530 foo531 foo532 foo533 foo534 foo535 foo536 foo537 foo538 foo539 foo540 foo541 foo542 foo543 foo544 foo545 foo546 foo547 foo548 foo549 foo550 foo551 foo552 foo553 foo554 foo555 foo556 foo557 foo558 foo559 foo560 foo561 foo562 foo563 foo564 foo565 foo566 foo567 foo568 foo569 foo570 foo571 foo572 foo573 foo574 foo575 foo576 foo577 foo578 foo579 foo580 foo581 foo582 foo583 foo584 foo585 foo586 foo587 foo588 foo589 foo590 foo591 foo592 foo593 foo594 foo595 foo596 foo597 foo598 foo599 foo600 foo601 foo602 foo603 foo604 foo605 foo606 foo607 foo608 foo609 foo610 foo611 foo612 foo613 foo614 foo615 foo616 foo617 foo618 foo619 foo620 foo621 foo622 foo623 foo624 foo625 foo626 foo627 foo628 foo629 foo630 foo631 foo632 foo633 foo634 foo635 foo636 foo637 foo638 foo639 foo640 foo641 foo642 foo643 foo644 foo645 foo646 foo647 foo648 foo649 foo650 foo651 foo652 foo653 foo654 foo655 foo656 foo657 foo658 foo659 foo660 foo661 foo662 foo663 foo664 foo665 foo666 foo667 foo668 foo669 foo670 foo671 foo672 foo673 foo674 foo675 foo676 foo677 foo678 foo679 foo680 foo681 foo682 foo683 foo684 foo685 foo686 foo687 foo688 foo689 foo690 foo691 foo692 foo693 foo694 foo695 foo696 foo697 foo698 foo699 foo700 foo701 foo702 foo703 foo704 foo705 foo706 foo707 foo708 foo709 foo710 foo711 foo712 foo713 foo714 foo715 foo716 foo717 foo718 foo719 foo720 foo721 foo722 foo723 foo724 foo725 foo726 foo727 foo728 foo729 foo730 foo731 foo732 foo733 foo734 foo735 foo736 foo737 foo738 foo739 foo740 foo741 foo742 foo743 foo744 foo745 foo746 foo747 foo748 foo749 foo750 foo751 foo752 foo753 foo754 foo755 foo756 foo757 foo758 foo759 foo760 foo761 foo762 foo763 foo764 foo765 foo766 foo767 foo768 foo769 foo770 foo771 foo772 foo773 foo774 foo775 foo776 foo777 foo778 foo779 foo780 foo781 foo782 foo783 foo784 foo785 foo786 foo787 foo788 foo789 foo790 foo791 foo792 foo793 foo794 foo795 foo796 foo797 foo798 foo799 foo800 foo801 foo802 foo803 foo804 foo805 foo806 foo807 foo808 foo809 foo810 foo811 foo812 foo813 foo814 foo815 foo816 foo817 foo818 foo819 foo820 foo821 foo822 foo823 foo824 foo825 foo826 foo827 foo828 foo829 foo830 foo831 foo832 foo833 foo834 foo835 foo836 foo837 foo838 foo839 foo840 foo841 foo842 foo843 foo844 foo845 foo846 foo847 foo848 foo849 foo850 foo851 foo852 foo853 foo854 foo855 foo856 foo857 foo858 foo859 foo860 foo861 foo862 foo863 foo864 foo865 foo866 foo867 foo868 foo869 foo870 foo871 foo872 foo873 foo874 foo875 foo876 foo877 foo878 foo879 foo880 foo881 foo882 foo883 foo884 foo885 foo886 foo887 foo888 foo889 foo890 foo891 foo892 foo893 foo894 foo895 foo896 foo897 foo898 foo899 foo900: hProp)

set_option maxRecDepth 500000
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 2000000
set_option trace.xsimp false
--variable (foo1 foo2 foo3 foo4 foo5 foo6 foo7 foo8 foo9 foo10 foo11 foo12 foo13 foo14 foo15 foo16 foo17 foo18 foo19 foo20 foo21 foo22 foo23 foo24 foo25 foo26 foo27 foo28 foo29 foo30 foo31 foo32 foo33 foo34 foo35 foo36 foo37 foo38 foo39 foo40 foo41 foo42 foo43 foo44 foo45 foo46 foo47 foo48 foo49 foo50 foo51 foo52 foo53 foo54 foo55 foo56 foo57 foo58 foo59 foo60 foo61 foo62 foo63 foo64 foo65 foo66 foo67 foo68 foo69 foo70 foo71 foo72 foo73 foo74 foo75 foo76 foo77 foo78 foo79 foo80 foo81 foo82 foo83 foo84 foo85 foo86 foo87 foo88 foo89 foo90 foo91 foo92 foo93 foo94 foo95 foo96 foo97 foo98 foo99 foo100 foo101 foo102 foo103 foo104 foo105 foo106 foo107 foo108 foo109 foo110 foo111 foo112 foo113 foo114 foo115 foo116 foo117 foo118 foo119 foo120 foo121 foo122 foo123 foo124 foo125 foo126 foo127 foo128 foo129 foo130 foo131 foo132 foo133 foo134 foo135 foo136 foo137 foo138 foo139 foo140 foo141 foo142 foo143 foo144 foo145 foo146 foo147 foo148 foo149 foo150 foo151 foo152 foo153 foo154 foo155 foo156 foo157 foo158 foo159 foo160 foo161 foo162 foo163 foo164 foo165 foo166 foo167 foo168 foo169 foo170 foo171 foo172 foo173 foo174 foo175 foo176 foo177 foo178 foo179 foo180 foo181 foo182 foo183 foo184 foo185 foo186 foo187 foo188 foo189 foo190 foo191 foo192 foo193 foo194 foo195 foo196 foo197 foo198 foo199 foo200 foo201 foo202 foo203 foo204 foo205 foo206 foo207 foo208 foo209 foo210 foo211 foo212 foo213 foo214 foo215 foo216 foo217 foo218 foo219 foo220 foo221 foo222 foo223 foo224 foo225 foo226 foo227 foo228 foo229 foo230 foo231 foo232 foo233 foo234 foo235 foo236 foo237 foo238 foo239 foo240 foo241 foo242 foo243 foo244 foo245 foo246 foo247 foo248 foo249 foo250 foo251 foo252 foo253 foo254 foo255 foo256 foo257 foo258 foo259 foo260 foo261 foo262 foo263 foo264 foo265 foo266 foo267 foo268 foo269 foo270 foo271 foo272 foo273 foo274 foo275 foo276 foo277 foo278 foo279 foo280 foo281 foo282 foo283 foo284 foo285 foo286 foo287 foo288 foo289 foo290 foo291 foo292 foo293 foo294 foo295 foo296 foo297 foo298 foo299 foo300 foo301 foo302 foo303 foo304 foo305 foo306 foo307 foo308 foo309 foo310 foo311 foo312 foo313 foo314 foo315 foo316 foo317 foo318 foo319 foo320 foo321 foo322 foo323 foo324 foo325 foo326 foo327 foo328 foo329 foo330 foo331 foo332 foo333 foo334 foo335 foo336 foo337 foo338 foo339 foo340 foo341 foo342 foo343 foo344 foo345 foo346 foo347 foo348 foo349 foo350 foo351 foo352 foo353 foo354 foo355 foo356 foo357 foo358 foo359 foo360 foo361 foo362 foo363 foo364 foo365 foo366 foo367 foo368 foo369 foo370 foo371 foo372 foo373 foo374 foo375 foo376 foo377 foo378 foo379 foo380 foo381 foo382 foo383 foo384 foo385 foo386 foo387 foo388 foo389 foo390 foo391 foo392 foo393 foo394 foo395 foo396 foo397 foo398 foo399 foo400 foo401 foo402 foo403 foo404 foo405 foo406 foo407 foo408 foo409 foo410 foo411 foo412 foo413 foo414 foo415 foo416 foo417 foo418 foo419 foo420 foo421 foo422 foo423 foo424 foo425 foo426 foo427 foo428 foo429 foo430 foo431 foo432 foo433 foo434 foo435 foo436 foo437 foo438 foo439 foo440 foo441 foo442 foo443 foo444 foo445 foo446 foo447 foo448 foo449 foo450 foo451 foo452 foo453 foo454 foo455 foo456 foo457 foo458 foo459 foo460 foo461 foo462 foo463 foo464 foo465 foo466 foo467 foo468 foo469 foo470 foo471 foo472 foo473 foo474 foo475 foo476 foo477 foo478 foo479 foo480 foo481 foo482 foo483 foo484 foo485 foo486 foo487 foo488 foo489 foo490 foo491 foo492 foo493 foo494 foo495 foo496 foo497 foo498 foo499 foo500 foo501 foo502 foo503 foo504 foo505 foo506 foo507 foo508 foo509 foo510 foo511 foo512 foo513 foo514 foo515 foo516 foo517 foo518 foo519 foo520 foo521 foo522 foo523 foo524 foo525 foo526 foo527 foo528 foo529 foo530 foo531 foo532 foo533 foo534 foo535 foo536 foo537 foo538 foo539 foo540 foo541 foo542 foo543 foo544 foo545 foo546 foo547 foo548 foo549 foo550 foo551 foo552 foo553 foo554 foo555 foo556 foo557 foo558 foo559 foo560 foo561 foo562 foo563 foo564 foo565 foo566 foo567 foo568 foo569 foo570 foo571 foo572 foo573 foo574 foo575 foo576 foo577 foo578 foo579 foo580 foo581 foo582 foo583 foo584 foo585 foo586 foo587 foo588 foo589 foo590 foo591 foo592 foo593 foo594 foo595 foo596 foo597 foo598 foo599 foo600 foo601 foo602 foo603 foo604 foo605 foo606 foo607 foo608 foo609 foo610 foo611 foo612 foo613 foo614 foo615 foo616 foo617 foo618 foo619 foo620 foo621 foo622 foo623 foo624 foo625 foo626 foo627 foo628 foo629 foo630 foo631 foo632 foo633 foo634 foo635 foo636 foo637 foo638 foo639 foo640 foo641 foo642 foo643 foo644 foo645 foo646 foo647 foo648 foo649 foo650 foo651 foo652 foo653 foo654 foo655 foo656 foo657 foo658 foo659 foo660 foo661 foo662 foo663 foo664 foo665 foo666 foo667 foo668 foo669 foo670 foo671 foo672 foo673 foo674 foo675 foo676 foo677 foo678 foo679 foo680 foo681 foo682 foo683 foo684 foo685 foo686 foo687 foo688 foo689 foo690 foo691 foo692 foo693 foo694 foo695 foo696 foo697 foo698 foo699 foo700 foo701 foo702 foo703 foo704 foo705 foo706 foo707 foo708 foo709 foo710 foo711 foo712 foo713 foo714 foo715 foo716 foo717 foo718 foo719 foo720 foo721 foo722 foo723 foo724 foo725 foo726 foo727 foo728 foo729 foo730 foo731 foo732 foo733 foo734 foo735 foo736 foo737 foo738 foo739 foo740 foo741 foo742 foo743 foo744 foo745 foo746 foo747 foo748 foo749 foo750 foo751 foo752 foo753 foo754 foo755 foo756 foo757 foo758 foo759 foo760 foo761 foo762 foo763 foo764 foo765 foo766 foo767 foo768 foo769 foo770 foo771 foo772 foo773 foo774 foo775 foo776 foo777 foo778 foo779 foo780 foo781 foo782 foo783 foo784 foo785 foo786 foo787 foo788 foo789 foo790 foo791 foo792 foo793 foo794 foo795 foo796 foo797 foo798 foo799 foo800 foo801 foo802 foo803 foo804 foo805 foo806 foo807 foo808 foo809 foo810 foo811 foo812 foo813 foo814 foo815 foo816 foo817 foo818 foo819 foo820 foo821 foo822 foo823 foo824 foo825 foo826 foo827 foo828 foo829 foo830 foo831 foo832 foo833 foo834 foo835 foo836 foo837 foo838 foo839 foo840 foo841 foo842 foo843 foo844 foo845 foo846 foo847 foo848 foo849 foo850 foo851 foo852 foo853 foo854 foo855 foo856 foo857 foo858 foo859 foo860 foo861 foo862 foo863 foo864 foo865 foo866 foo867 foo868 foo869 foo870 foo871 foo872 foo873 foo874 foo875 foo876 foo877 foo878 foo879 foo880 foo881 foo882 foo883 foo884 foo885 foo886 foo887 foo888 foo889 foo890 foo891 foo892 foo893 foo894 foo895 foo896 foo897 foo898 foo899 foo900: hProp)
axiom foo1 : hProp
axiom foo2 : hProp
axiom foo3 : hProp
axiom foo4 : hProp
axiom foo5 : hProp
axiom foo6 : hProp
axiom foo7 : hProp
axiom foo8 : hProp
axiom foo9 : hProp
axiom foo10 : hProp
axiom foo11 : hProp
axiom foo12 : hProp
axiom foo13 : hProp
axiom foo14 : hProp
axiom foo15 : hProp
axiom foo16 : hProp
axiom foo17 : hProp
axiom foo18 : hProp
axiom foo19 : hProp
axiom foo20 : hProp
axiom foo21 : hProp
axiom foo22 : hProp
axiom foo23 : hProp
axiom foo24 : hProp
axiom foo25 : hProp
axiom foo26 : hProp
axiom foo27 : hProp
axiom foo28 : hProp
axiom foo29 : hProp
axiom foo30 : hProp
axiom foo31 : hProp
axiom foo32 : hProp
axiom foo33 : hProp
axiom foo34 : hProp
axiom foo35 : hProp
axiom foo36 : hProp
axiom foo37 : hProp
axiom foo38 : hProp
axiom foo39 : hProp
axiom foo40 : hProp
axiom foo41 : hProp
axiom foo42 : hProp
axiom foo43 : hProp
axiom foo44 : hProp
axiom foo45 : hProp
axiom foo46 : hProp
axiom foo47 : hProp
axiom foo48 : hProp
axiom foo49 : hProp
axiom foo50 : hProp
axiom foo51 : hProp
axiom foo52 : hProp
axiom foo53 : hProp
axiom foo54 : hProp
axiom foo55 : hProp
axiom foo56 : hProp
axiom foo57 : hProp
axiom foo58 : hProp
axiom foo59 : hProp
axiom foo60 : hProp
axiom foo61 : hProp
axiom foo62 : hProp
axiom foo63 : hProp
axiom foo64 : hProp
axiom foo65 : hProp
axiom foo66 : hProp
axiom foo67 : hProp
axiom foo68 : hProp
axiom foo69 : hProp
axiom foo70 : hProp
axiom foo71 : hProp
axiom foo72 : hProp
axiom foo73 : hProp
axiom foo74 : hProp
axiom foo75 : hProp
axiom foo76 : hProp
axiom foo77 : hProp
axiom foo78 : hProp
axiom foo79 : hProp
axiom foo80 : hProp
axiom foo81 : hProp
axiom foo82 : hProp
axiom foo83 : hProp
axiom foo84 : hProp
axiom foo85 : hProp
axiom foo86 : hProp
axiom foo87 : hProp
axiom foo88 : hProp
axiom foo89 : hProp
axiom foo90 : hProp
axiom foo91 : hProp
axiom foo92 : hProp
axiom foo93 : hProp
axiom foo94 : hProp
axiom foo95 : hProp
axiom foo96 : hProp
axiom foo97 : hProp
axiom foo98 : hProp
axiom foo99 : hProp
axiom foo100 : hProp
axiom foo101 : hProp
axiom foo102 : hProp
axiom foo103 : hProp
axiom foo104 : hProp
axiom foo105 : hProp
axiom foo106 : hProp
axiom foo107 : hProp
axiom foo108 : hProp
axiom foo109 : hProp
axiom foo110 : hProp
axiom foo111 : hProp
axiom foo112 : hProp
axiom foo113 : hProp
axiom foo114 : hProp
axiom foo115 : hProp
axiom foo116 : hProp
axiom foo117 : hProp
axiom foo118 : hProp
axiom foo119 : hProp
axiom foo120 : hProp
axiom foo121 : hProp
axiom foo122 : hProp
axiom foo123 : hProp
axiom foo124 : hProp
axiom foo125 : hProp
axiom foo126 : hProp
axiom foo127 : hProp
axiom foo128 : hProp
axiom foo129 : hProp
axiom foo130 : hProp
axiom foo131 : hProp
axiom foo132 : hProp
axiom foo133 : hProp
axiom foo134 : hProp
axiom foo135 : hProp
axiom foo136 : hProp
axiom foo137 : hProp
axiom foo138 : hProp
axiom foo139 : hProp
axiom foo140 : hProp
axiom foo141 : hProp
axiom foo142 : hProp
axiom foo143 : hProp
axiom foo144 : hProp
axiom foo145 : hProp
axiom foo146 : hProp
axiom foo147 : hProp
axiom foo148 : hProp
axiom foo149 : hProp
axiom foo150 : hProp
axiom foo151 : hProp
axiom foo152 : hProp
axiom foo153 : hProp
axiom foo154 : hProp
axiom foo155 : hProp
axiom foo156 : hProp
axiom foo157 : hProp
axiom foo158 : hProp
axiom foo159 : hProp
axiom foo160 : hProp
axiom foo161 : hProp
axiom foo162 : hProp
axiom foo163 : hProp
axiom foo164 : hProp
axiom foo165 : hProp
axiom foo166 : hProp
axiom foo167 : hProp
axiom foo168 : hProp
axiom foo169 : hProp
axiom foo170 : hProp
axiom foo171 : hProp
axiom foo172 : hProp
axiom foo173 : hProp
axiom foo174 : hProp
axiom foo175 : hProp
axiom foo176 : hProp
axiom foo177 : hProp
axiom foo178 : hProp
axiom foo179 : hProp
axiom foo180 : hProp
axiom foo181 : hProp
axiom foo182 : hProp
axiom foo183 : hProp
axiom foo184 : hProp
axiom foo185 : hProp
axiom foo186 : hProp
axiom foo187 : hProp
axiom foo188 : hProp
axiom foo189 : hProp
axiom foo190 : hProp
axiom foo191 : hProp
axiom foo192 : hProp
axiom foo193 : hProp
axiom foo194 : hProp
axiom foo195 : hProp
axiom foo196 : hProp
axiom foo197 : hProp
axiom foo198 : hProp
axiom foo199 : hProp
axiom foo200 : hProp
axiom foo201 : hProp
axiom foo202 : hProp
axiom foo203 : hProp
axiom foo204 : hProp
axiom foo205 : hProp
axiom foo206 : hProp
axiom foo207 : hProp
axiom foo208 : hProp
axiom foo209 : hProp
axiom foo210 : hProp
axiom foo211 : hProp
axiom foo212 : hProp
axiom foo213 : hProp
axiom foo214 : hProp
axiom foo215 : hProp
axiom foo216 : hProp
axiom foo217 : hProp
axiom foo218 : hProp
axiom foo219 : hProp
axiom foo220 : hProp
axiom foo221 : hProp
axiom foo222 : hProp
axiom foo223 : hProp
axiom foo224 : hProp
axiom foo225 : hProp
axiom foo226 : hProp
axiom foo227 : hProp
axiom foo228 : hProp
axiom foo229 : hProp
axiom foo230 : hProp
axiom foo231 : hProp
axiom foo232 : hProp
axiom foo233 : hProp
axiom foo234 : hProp
axiom foo235 : hProp
axiom foo236 : hProp
axiom foo237 : hProp
axiom foo238 : hProp
axiom foo239 : hProp
axiom foo240 : hProp
axiom foo241 : hProp
axiom foo242 : hProp
axiom foo243 : hProp
axiom foo244 : hProp
axiom foo245 : hProp
axiom foo246 : hProp
axiom foo247 : hProp
axiom foo248 : hProp
axiom foo249 : hProp
axiom foo250 : hProp
axiom foo251 : hProp
axiom foo252 : hProp
axiom foo253 : hProp
axiom foo254 : hProp
axiom foo255 : hProp
axiom foo256 : hProp
axiom foo257 : hProp
axiom foo258 : hProp
axiom foo259 : hProp
axiom foo260 : hProp
axiom foo261 : hProp
axiom foo262 : hProp
axiom foo263 : hProp
axiom foo264 : hProp
axiom foo265 : hProp
axiom foo266 : hProp
axiom foo267 : hProp
axiom foo268 : hProp
axiom foo269 : hProp
axiom foo270 : hProp
axiom foo271 : hProp
axiom foo272 : hProp
axiom foo273 : hProp
axiom foo274 : hProp
axiom foo275 : hProp
axiom foo276 : hProp
axiom foo277 : hProp
axiom foo278 : hProp
axiom foo279 : hProp
axiom foo280 : hProp
axiom foo281 : hProp
axiom foo282 : hProp
axiom foo283 : hProp
axiom foo284 : hProp
axiom foo285 : hProp
axiom foo286 : hProp
axiom foo287 : hProp
axiom foo288 : hProp
axiom foo289 : hProp
axiom foo290 : hProp
axiom foo291 : hProp
axiom foo292 : hProp
axiom foo293 : hProp
axiom foo294 : hProp
axiom foo295 : hProp
axiom foo296 : hProp
axiom foo297 : hProp
axiom foo298 : hProp
axiom foo299 : hProp
axiom foo300 : hProp
axiom foo301 : hProp
axiom foo302 : hProp
axiom foo303 : hProp
axiom foo304 : hProp
axiom foo305 : hProp
axiom foo306 : hProp
axiom foo307 : hProp
axiom foo308 : hProp
axiom foo309 : hProp
axiom foo310 : hProp
axiom foo311 : hProp
axiom foo312 : hProp
axiom foo313 : hProp
axiom foo314 : hProp
axiom foo315 : hProp
axiom foo316 : hProp
axiom foo317 : hProp
axiom foo318 : hProp
axiom foo319 : hProp
axiom foo320 : hProp
axiom foo321 : hProp
axiom foo322 : hProp
axiom foo323 : hProp
axiom foo324 : hProp
axiom foo325 : hProp
axiom foo326 : hProp
axiom foo327 : hProp
axiom foo328 : hProp
axiom foo329 : hProp
axiom foo330 : hProp
axiom foo331 : hProp
axiom foo332 : hProp
axiom foo333 : hProp
axiom foo334 : hProp
axiom foo335 : hProp
axiom foo336 : hProp
axiom foo337 : hProp
axiom foo338 : hProp
axiom foo339 : hProp
axiom foo340 : hProp
axiom foo341 : hProp
axiom foo342 : hProp
axiom foo343 : hProp
axiom foo344 : hProp
axiom foo345 : hProp
axiom foo346 : hProp
axiom foo347 : hProp
axiom foo348 : hProp
axiom foo349 : hProp
axiom foo350 : hProp
axiom foo351 : hProp
axiom foo352 : hProp
axiom foo353 : hProp
axiom foo354 : hProp
axiom foo355 : hProp
axiom foo356 : hProp
axiom foo357 : hProp
axiom foo358 : hProp
axiom foo359 : hProp
axiom foo360 : hProp
axiom foo361 : hProp
axiom foo362 : hProp
axiom foo363 : hProp
axiom foo364 : hProp
axiom foo365 : hProp
axiom foo366 : hProp
axiom foo367 : hProp
axiom foo368 : hProp
axiom foo369 : hProp
axiom foo370 : hProp
axiom foo371 : hProp
axiom foo372 : hProp
axiom foo373 : hProp
axiom foo374 : hProp
axiom foo375 : hProp
axiom foo376 : hProp
axiom foo377 : hProp
axiom foo378 : hProp
axiom foo379 : hProp
axiom foo380 : hProp
axiom foo381 : hProp
axiom foo382 : hProp
axiom foo383 : hProp
axiom foo384 : hProp
axiom foo385 : hProp
axiom foo386 : hProp
axiom foo387 : hProp
axiom foo388 : hProp
axiom foo389 : hProp
axiom foo390 : hProp
axiom foo391 : hProp
axiom foo392 : hProp
axiom foo393 : hProp
axiom foo394 : hProp
axiom foo395 : hProp
axiom foo396 : hProp
axiom foo397 : hProp
axiom foo398 : hProp
axiom foo399 : hProp
axiom foo400 : hProp
axiom foo401 : hProp
axiom foo402 : hProp
axiom foo403 : hProp
axiom foo404 : hProp
axiom foo405 : hProp
axiom foo406 : hProp
axiom foo407 : hProp
axiom foo408 : hProp
axiom foo409 : hProp
axiom foo410 : hProp
axiom foo411 : hProp
axiom foo412 : hProp
axiom foo413 : hProp
axiom foo414 : hProp
axiom foo415 : hProp
axiom foo416 : hProp
axiom foo417 : hProp
axiom foo418 : hProp
axiom foo419 : hProp
axiom foo420 : hProp
axiom foo421 : hProp
axiom foo422 : hProp
axiom foo423 : hProp
axiom foo424 : hProp
axiom foo425 : hProp
axiom foo426 : hProp
axiom foo427 : hProp
axiom foo428 : hProp
axiom foo429 : hProp
axiom foo430 : hProp
axiom foo431 : hProp
axiom foo432 : hProp
axiom foo433 : hProp
axiom foo434 : hProp
axiom foo435 : hProp
axiom foo436 : hProp
axiom foo437 : hProp
axiom foo438 : hProp
axiom foo439 : hProp
axiom foo440 : hProp
axiom foo441 : hProp
axiom foo442 : hProp
axiom foo443 : hProp
axiom foo444 : hProp
axiom foo445 : hProp
axiom foo446 : hProp
axiom foo447 : hProp
axiom foo448 : hProp
axiom foo449 : hProp
axiom foo450 : hProp
axiom foo451 : hProp
axiom foo452 : hProp
axiom foo453 : hProp
axiom foo454 : hProp
axiom foo455 : hProp
axiom foo456 : hProp
axiom foo457 : hProp
axiom foo458 : hProp
axiom foo459 : hProp
axiom foo460 : hProp
axiom foo461 : hProp
axiom foo462 : hProp
axiom foo463 : hProp
axiom foo464 : hProp
axiom foo465 : hProp
axiom foo466 : hProp
axiom foo467 : hProp
axiom foo468 : hProp
axiom foo469 : hProp
axiom foo470 : hProp
axiom foo471 : hProp
axiom foo472 : hProp
axiom foo473 : hProp
axiom foo474 : hProp
axiom foo475 : hProp
axiom foo476 : hProp
axiom foo477 : hProp
axiom foo478 : hProp
axiom foo479 : hProp
axiom foo480 : hProp
axiom foo481 : hProp
axiom foo482 : hProp
axiom foo483 : hProp
axiom foo484 : hProp
axiom foo485 : hProp
axiom foo486 : hProp
axiom foo487 : hProp
axiom foo488 : hProp
axiom foo489 : hProp
axiom foo490 : hProp
axiom foo491 : hProp
axiom foo492 : hProp
axiom foo493 : hProp
axiom foo494 : hProp
axiom foo495 : hProp
axiom foo496 : hProp
axiom foo497 : hProp
axiom foo498 : hProp
axiom foo499 : hProp
axiom foo500 : hProp
axiom foo501 : hProp
axiom foo502 : hProp
axiom foo503 : hProp
axiom foo504 : hProp
axiom foo505 : hProp
axiom foo506 : hProp
axiom foo507 : hProp
axiom foo508 : hProp
axiom foo509 : hProp
axiom foo510 : hProp
axiom foo511 : hProp
axiom foo512 : hProp
axiom foo513 : hProp
axiom foo514 : hProp
axiom foo515 : hProp
axiom foo516 : hProp
axiom foo517 : hProp
axiom foo518 : hProp
axiom foo519 : hProp
axiom foo520 : hProp
axiom foo521 : hProp
axiom foo522 : hProp
axiom foo523 : hProp
axiom foo524 : hProp
axiom foo525 : hProp
axiom foo526 : hProp
axiom foo527 : hProp
axiom foo528 : hProp
axiom foo529 : hProp
axiom foo530 : hProp
axiom foo531 : hProp
axiom foo532 : hProp
axiom foo533 : hProp
axiom foo534 : hProp
axiom foo535 : hProp
axiom foo536 : hProp
axiom foo537 : hProp
axiom foo538 : hProp
axiom foo539 : hProp
axiom foo540 : hProp
axiom foo541 : hProp
axiom foo542 : hProp
axiom foo543 : hProp
axiom foo544 : hProp
axiom foo545 : hProp
axiom foo546 : hProp
axiom foo547 : hProp
axiom foo548 : hProp
axiom foo549 : hProp
axiom foo550 : hProp
axiom foo551 : hProp
axiom foo552 : hProp
axiom foo553 : hProp
axiom foo554 : hProp
axiom foo555 : hProp
axiom foo556 : hProp
axiom foo557 : hProp
axiom foo558 : hProp
axiom foo559 : hProp
axiom foo560 : hProp
axiom foo561 : hProp
axiom foo562 : hProp
axiom foo563 : hProp
axiom foo564 : hProp
axiom foo565 : hProp
axiom foo566 : hProp
axiom foo567 : hProp
axiom foo568 : hProp
axiom foo569 : hProp
axiom foo570 : hProp
axiom foo571 : hProp
axiom foo572 : hProp
axiom foo573 : hProp
axiom foo574 : hProp
axiom foo575 : hProp
axiom foo576 : hProp
axiom foo577 : hProp
axiom foo578 : hProp
axiom foo579 : hProp
axiom foo580 : hProp
axiom foo581 : hProp
axiom foo582 : hProp
axiom foo583 : hProp
axiom foo584 : hProp
axiom foo585 : hProp
axiom foo586 : hProp
axiom foo587 : hProp
axiom foo588 : hProp
axiom foo589 : hProp
axiom foo590 : hProp
axiom foo591 : hProp
axiom foo592 : hProp
axiom foo593 : hProp
axiom foo594 : hProp
axiom foo595 : hProp
axiom foo596 : hProp
axiom foo597 : hProp
axiom foo598 : hProp
axiom foo599 : hProp
axiom foo600 : hProp
axiom foo601 : hProp
axiom foo602 : hProp
axiom foo603 : hProp
axiom foo604 : hProp
axiom foo605 : hProp
axiom foo606 : hProp
axiom foo607 : hProp
axiom foo608 : hProp
axiom foo609 : hProp
axiom foo610 : hProp
axiom foo611 : hProp
axiom foo612 : hProp
axiom foo613 : hProp
axiom foo614 : hProp
axiom foo615 : hProp
axiom foo616 : hProp
axiom foo617 : hProp
axiom foo618 : hProp
axiom foo619 : hProp
axiom foo620 : hProp
axiom foo621 : hProp
axiom foo622 : hProp
axiom foo623 : hProp
axiom foo624 : hProp
axiom foo625 : hProp
axiom foo626 : hProp
axiom foo627 : hProp
axiom foo628 : hProp
axiom foo629 : hProp
axiom foo630 : hProp
axiom foo631 : hProp
axiom foo632 : hProp
axiom foo633 : hProp
axiom foo634 : hProp
axiom foo635 : hProp
axiom foo636 : hProp
axiom foo637 : hProp
axiom foo638 : hProp
axiom foo639 : hProp
axiom foo640 : hProp
axiom foo641 : hProp
axiom foo642 : hProp
axiom foo643 : hProp
axiom foo644 : hProp
axiom foo645 : hProp
axiom foo646 : hProp
axiom foo647 : hProp
axiom foo648 : hProp
axiom foo649 : hProp
axiom foo650 : hProp
axiom foo651 : hProp
axiom foo652 : hProp
axiom foo653 : hProp
axiom foo654 : hProp
axiom foo655 : hProp
axiom foo656 : hProp
axiom foo657 : hProp
axiom foo658 : hProp
axiom foo659 : hProp
axiom foo660 : hProp
axiom foo661 : hProp
axiom foo662 : hProp
axiom foo663 : hProp
axiom foo664 : hProp
axiom foo665 : hProp
axiom foo666 : hProp
axiom foo667 : hProp
axiom foo668 : hProp
axiom foo669 : hProp
axiom foo670 : hProp
axiom foo671 : hProp
axiom foo672 : hProp
axiom foo673 : hProp
axiom foo674 : hProp
axiom foo675 : hProp
axiom foo676 : hProp
axiom foo677 : hProp
axiom foo678 : hProp
axiom foo679 : hProp
axiom foo680 : hProp
axiom foo681 : hProp
axiom foo682 : hProp
axiom foo683 : hProp
axiom foo684 : hProp
axiom foo685 : hProp
axiom foo686 : hProp
axiom foo687 : hProp
axiom foo688 : hProp
axiom foo689 : hProp
axiom foo690 : hProp
axiom foo691 : hProp
axiom foo692 : hProp
axiom foo693 : hProp
axiom foo694 : hProp
axiom foo695 : hProp
axiom foo696 : hProp
axiom foo697 : hProp
axiom foo698 : hProp
axiom foo699 : hProp
axiom foo700 : hProp
axiom foo701 : hProp
axiom foo702 : hProp
axiom foo703 : hProp
axiom foo704 : hProp
axiom foo705 : hProp
axiom foo706 : hProp
axiom foo707 : hProp
axiom foo708 : hProp
axiom foo709 : hProp
axiom foo710 : hProp
axiom foo711 : hProp
axiom foo712 : hProp
axiom foo713 : hProp
axiom foo714 : hProp
axiom foo715 : hProp
axiom foo716 : hProp
axiom foo717 : hProp
axiom foo718 : hProp
axiom foo719 : hProp
axiom foo720 : hProp
axiom foo721 : hProp
axiom foo722 : hProp
axiom foo723 : hProp
axiom foo724 : hProp
axiom foo725 : hProp
axiom foo726 : hProp
axiom foo727 : hProp
axiom foo728 : hProp
axiom foo729 : hProp
axiom foo730 : hProp
axiom foo731 : hProp
axiom foo732 : hProp
axiom foo733 : hProp
axiom foo734 : hProp
axiom foo735 : hProp
axiom foo736 : hProp
axiom foo737 : hProp
axiom foo738 : hProp
axiom foo739 : hProp
axiom foo740 : hProp
axiom foo741 : hProp
axiom foo742 : hProp
axiom foo743 : hProp
axiom foo744 : hProp
axiom foo745 : hProp
axiom foo746 : hProp
axiom foo747 : hProp
axiom foo748 : hProp
axiom foo749 : hProp
axiom foo750 : hProp
axiom foo751 : hProp
axiom foo752 : hProp
axiom foo753 : hProp
axiom foo754 : hProp
axiom foo755 : hProp
axiom foo756 : hProp
axiom foo757 : hProp
axiom foo758 : hProp
axiom foo759 : hProp
axiom foo760 : hProp
axiom foo761 : hProp
axiom foo762 : hProp
axiom foo763 : hProp
axiom foo764 : hProp
axiom foo765 : hProp
axiom foo766 : hProp
axiom foo767 : hProp
axiom foo768 : hProp
axiom foo769 : hProp
axiom foo770 : hProp
axiom foo771 : hProp
axiom foo772 : hProp
axiom foo773 : hProp
axiom foo774 : hProp
axiom foo775 : hProp
axiom foo776 : hProp
axiom foo777 : hProp
axiom foo778 : hProp
axiom foo779 : hProp
axiom foo780 : hProp
axiom foo781 : hProp
axiom foo782 : hProp
axiom foo783 : hProp
axiom foo784 : hProp
axiom foo785 : hProp
axiom foo786 : hProp
axiom foo787 : hProp
axiom foo788 : hProp
axiom foo789 : hProp
axiom foo790 : hProp
axiom foo791 : hProp
axiom foo792 : hProp
axiom foo793 : hProp
axiom foo794 : hProp
axiom foo795 : hProp
axiom foo796 : hProp
axiom foo797 : hProp
axiom foo798 : hProp
axiom foo799 : hProp
axiom foo800 : hProp
axiom foo801 : hProp
axiom foo802 : hProp
axiom foo803 : hProp
axiom foo804 : hProp
axiom foo805 : hProp
axiom foo806 : hProp
axiom foo807 : hProp
axiom foo808 : hProp
axiom foo809 : hProp
axiom foo810 : hProp
axiom foo811 : hProp
axiom foo812 : hProp
axiom foo813 : hProp
axiom foo814 : hProp
axiom foo815 : hProp
axiom foo816 : hProp
axiom foo817 : hProp
axiom foo818 : hProp
axiom foo819 : hProp
axiom foo820 : hProp
axiom foo821 : hProp
axiom foo822 : hProp
axiom foo823 : hProp
axiom foo824 : hProp
axiom foo825 : hProp
axiom foo826 : hProp
axiom foo827 : hProp
axiom foo828 : hProp
axiom foo829 : hProp
axiom foo830 : hProp
axiom foo831 : hProp
axiom foo832 : hProp
axiom foo833 : hProp
axiom foo834 : hProp
axiom foo835 : hProp
axiom foo836 : hProp
axiom foo837 : hProp
axiom foo838 : hProp
axiom foo839 : hProp
axiom foo840 : hProp
axiom foo841 : hProp
axiom foo842 : hProp
axiom foo843 : hProp
axiom foo844 : hProp
axiom foo845 : hProp
axiom foo846 : hProp
axiom foo847 : hProp
axiom foo848 : hProp
axiom foo849 : hProp
axiom foo850 : hProp
axiom foo851 : hProp
axiom foo852 : hProp
axiom foo853 : hProp
axiom foo854 : hProp
axiom foo855 : hProp
axiom foo856 : hProp
axiom foo857 : hProp
axiom foo858 : hProp
axiom foo859 : hProp
axiom foo860 : hProp
axiom foo861 : hProp
axiom foo862 : hProp
axiom foo863 : hProp
axiom foo864 : hProp
axiom foo865 : hProp
axiom foo866 : hProp
axiom foo867 : hProp
axiom foo868 : hProp
axiom foo869 : hProp
axiom foo870 : hProp
axiom foo871 : hProp
axiom foo872 : hProp
axiom foo873 : hProp
axiom foo874 : hProp
axiom foo875 : hProp
axiom foo876 : hProp
axiom foo877 : hProp
axiom foo878 : hProp
axiom foo879 : hProp
axiom foo880 : hProp
axiom foo881 : hProp
axiom foo882 : hProp
axiom foo883 : hProp
axiom foo884 : hProp
axiom foo885 : hProp
axiom foo886 : hProp
axiom foo887 : hProp
axiom foo888 : hProp
axiom foo889 : hProp
axiom foo890 : hProp
axiom foo891 : hProp
axiom foo892 : hProp
axiom foo893 : hProp
axiom foo894 : hProp
axiom foo895 : hProp
axiom foo896 : hProp
axiom foo897 : hProp
axiom foo898 : hProp
axiom foo899 : hProp
axiom foo900 : hProp

abbrev lhs : hProp :=  foo821 ∗ foo200 ∗ foo231 ∗ foo797 ∗ foo249 ∗ foo788 ∗ foo91 ∗ foo702 ∗ foo140 ∗ foo418 ∗
  foo753 ∗ foo898 ∗ foo471 ∗ foo311 ∗ foo438 ∗ foo343 ∗ foo285 ∗ foo274 ∗ foo301 ∗ foo272 ∗
  foo288 ∗ foo336 ∗ foo95 ∗ foo362 ∗ foo895 ∗ foo642 ∗ foo652 ∗ foo215 ∗ foo556 ∗ foo885 ∗
  foo675 ∗ foo426 ∗ foo721 ∗ foo604 ∗ foo182 ∗ foo496 ∗ foo277 ∗ foo476 ∗ foo440 ∗ foo306 ∗
  foo669 ∗ foo875 ∗ foo509 ∗ foo757 ∗ foo432 ∗ foo533 ∗ foo367 ∗ foo88 ∗ foo148 ∗ foo374 ∗
  foo4 ∗ foo727 ∗ foo1 ∗ foo799 ∗ foo293 ∗ foo827 ∗ foo73 ∗ foo828 ∗ foo685 ∗ foo589 ∗
  foo42 ∗ foo93 ∗ foo582 ∗ foo31 ∗ foo501 ∗ foo696 ∗ foo235 ∗ foo548 ∗ foo431 ∗ foo172 ∗
  foo655 ∗ foo10 ∗ foo848 ∗ foo125 ∗ foo296 ∗ foo714 ∗ foo303 ∗ foo334 ∗ foo472 ∗ foo728 ∗
  foo162 ∗ foo534 ∗ foo654 ∗ foo869 ∗ foo206 ∗ foo597 ∗ foo271 ∗ foo363 ∗ foo386 ∗ foo671 ∗
  foo531 ∗ foo535 ∗ foo733 ∗ foo326 ∗ foo6 ∗ foo60 ∗ foo782 ∗ foo397 ∗ foo116 ∗ foo779 ∗
  foo137 ∗ foo813 ∗ foo327 ∗ foo109 ∗ foo286 ∗ foo328 ∗ foo643 ∗ foo48 ∗ foo865 ∗ foo149 ∗
  foo136 ∗ foo129 ∗ foo662 ∗ foo36 ∗ foo683 ∗ foo265 ∗ foo864 ∗ foo346 ∗ foo764 ∗ foo465 ∗
  foo550 ∗ foo736 ∗ foo370 ∗ foo772 ∗ foo369 ∗ foo843 ∗ foo775 ∗ foo152 ∗ foo672 ∗ foo615 ∗
  foo674 ∗ foo21 ∗ foo801 ∗ foo23 ∗ foo446 ∗ foo786 ∗ foo264 ∗ foo364 ∗ foo648 ∗ foo15 ∗
  foo195 ∗ foo227 ∗ foo849 ∗ foo457 ∗ foo70 ∗ foo636 ∗ foo495 ∗ foo378 ∗ foo331 ∗ foo454 ∗
  foo479 ∗ foo873 ∗ foo211 ∗ foo111 ∗ foo541 ∗ foo824 ∗ foo653 ∗ foo489 ∗ foo348 ∗ foo752 ∗
  foo320 ∗ foo743 ∗ foo542 ∗ foo259 ∗ foo673 ∗ foo514 ∗ foo412 ∗ foo525 ∗ foo151 ∗ foo220 ∗
  foo526 ∗ foo157 ∗ foo100 ∗ foo610 ∗ foo527 ∗ foo40 ∗ foo852 ∗ foo169 ∗ foo708 ∗ foo646 ∗
  foo716 ∗ foo240 ∗ foo850 ∗ foo842 ∗ foo803 ∗ foo682 ∗ foo878 ∗ foo12 ∗ foo310 ∗ foo302 ∗
  foo467 ∗ foo175 ∗ foo622 ∗ foo874 ∗ foo352 ∗ foo406 ∗ foo177 ∗ foo368 ∗ foo690 ∗ foo776 ∗
  foo121 ∗ foo806 ∗ foo701 ∗ foo396 ∗ foo118 ∗ foo605 ∗ foo783 ∗ foo325 ∗ foo417 ∗ foo751 ∗
  foo825 ∗ foo357 ∗ foo57 ∗ foo841 ∗ foo599 ∗ foo863 ∗ foo858 ∗ foo784 ∗ foo718 ∗ foo377 ∗
  foo703 ∗ foo458 ∗ foo345 ∗ foo411 ∗ foo107 ∗ foo243 ∗ foo435 ∗ foo114 ∗ foo443 ∗ foo126 ∗
  foo34 ∗ foo104 ∗ foo159 ∗ foo62 ∗ foo700 ∗ foo899 ∗ foo820 ∗ foo854 ∗ foo387 ∗ foo768 ∗
  foo120 ∗ foo205 ∗ foo181 ∗ foo436 ∗ foo51 ∗ foo639 ∗ foo133 ∗ foo838 ∗ foo69 ∗ foo428 ∗
  foo425 ∗ foo72 ∗ foo717 ∗ foo581 ∗ foo544 ∗ foo372 ∗ foo295 ∗ foo602 ∗ foo132 ∗ foo161 ∗
  foo393 ∗ foo506 ∗ foo86 ∗ foo521 ∗ foo770 ∗ foo376 ∗ foo219 ∗ foo108 ∗ foo713 ∗ foo560 ∗
  foo808 ∗ foo633 ∗ foo68 ∗ foo22 ∗ foo63 ∗ foo892 ∗ foo606 ∗ foo307 ∗ foo862 ∗ foo317 ∗
  foo694 ∗ foo785 ∗ foo810 ∗ foo667 ∗ foo818 ∗ foo840 ∗ foo563 ∗ foo595 ∗ foo101 ∗ foo855 ∗
  foo77 ∗ foo355 ∗ foo300 ∗ foo746 ∗ foo226 ∗ foo603 ∗ foo313 ∗ foo598 ∗ foo196 ∗ foo445 ∗
  foo392 ∗ foo394 ∗ foo519 ∗ foo877 ∗ foo266 ∗ foo879 ∗ foo793 ∗ foo585 ∗ foo551 ∗ foo623 ∗
  foo462 ∗ foo839 ∗ foo586 ∗ foo744 ∗ foo365 ∗ foo192 ∗ foo134 ∗ foo737 ∗ foo609 ∗ foo881 ∗
  foo25 ∗ foo691 ∗ foo795 ∗ foo117 ∗ foo58 ∗ foo638 ∗ foo398 ∗ foo532 ∗ foo453 ∗ foo444 ∗
  foo566 ∗ foo178 ∗ foo184 ∗ foo284 ∗ foo218 ∗ foo500 ∗ foo80 ∗ foo475 ∗ foo319 ∗ foo106 ∗
  foo762 ∗ foo611 ∗ foo381 ∗ foo724 ∗ foo802 ∗ foo19 ∗ foo601 ∗ foo478 ∗ foo540 ∗ foo261 ∗
  foo539 ∗ foo268 ∗ foo128 ∗ foo860 ∗ foo255 ∗ foo335 ∗ foo704 ∗ foo698 ∗ foo44 ∗ foo455 ∗
  foo760 ∗ foo439 ∗ foo732 ∗ foo861 ∗ foo575 ∗ foo253 ∗ foo37 ∗ foo124 ∗ foo269 ∗ foo449 ∗
  foo608 ∗ foo127 ∗ foo71 ∗ foo154 ∗ foo545 ∗ foo730 ∗ foo168 ∗ foo684 ∗ foo836 ∗ foo787 ∗
  foo383 ∗ foo447 ∗ foo562 ∗ foo880 ∗ foo282 ∗ foo680 ∗ foo796 ∗ foo290 ∗ foo232 ∗ foo56 ∗
  foo528 ∗ foo173 ∗ foo644 ∗ foo755 ∗ foo353 ∗ foo634 ∗ foo871 ∗ foo160 ∗ foo790 ∗ foo246 ∗
  foo179 ∗ foo569 ∗ foo229 ∗ foo171 ∗ foo769 ∗ foo186 ∗ foo430 ∗ foo607 ∗ foo113 ∗ foo731 ∗
  foo409 ∗ foo767 ∗ foo82 ∗ foo49 ∗ foo735 ∗ foo315 ∗ foo657 ∗ foo344 ∗ foo774 ∗ foo64 ∗
  foo567 ∗ foo494 ∗ foo536 ∗ foo866 ∗ foo587 ∗ foo403 ∗ foo18 ∗ foo292 ∗ foo887 ∗ foo754 ∗
  foo725 ∗ foo547 ∗ foo742 ∗ foo389 ∗ foo314 ∗ foo276 ∗ foo423 ∗ foo110 ∗ foo234 ∗ foo197 ∗
  foo316 ∗ foo616 ∗ foo798 ∗ foo81 ∗ foo5 ∗ foo553 ∗ foo448 ∗ foo480 ∗ foo641 ∗ foo33 ∗
  foo549 ∗ foo613 ∗ foo2 ∗ foo97 ∗ foo748 ∗ foo697 ∗ foo629 ∗ foo203 ∗ foo617 ∗ foo322 ∗
  foo583 ∗ foo897 ∗ foo729 ∗ foo835 ∗ foo199 ∗ foo16 ∗ foo373 ∗ foo379 ∗ foo415 ∗ foo811 ∗
  foo347 ∗ foo679 ∗ foo664 ∗ foo807 ∗ foo41 ∗ foo115 ∗ foo853 ∗ foo473 ∗ foo180 ∗ foo135 ∗
  foo61 ∗ foo490 ∗ foo651 ∗ foo214 ∗ foo208 ∗ foo658 ∗ foo413 ∗ foo85 ∗ foo441 ∗ foo822 ∗
  foo452 ∗ foo188 ∗ foo96 ∗ foo670 ∗ foo79 ∗ foo279 ∗ foo552 ∗ foo280 ∗ foo590 ∗ foo99 ∗
  foo230 ∗ foo158 ∗ foo241 ∗ foo305 ∗ foo640 ∗ foo515 ∗ foo103 ∗ foo52 ∗ foo558 ∗ foo190 ∗
  foo659 ∗ foo747 ∗ foo222 ∗ foo524 ∗ foo637 ∗ foo131 ∗ foo202 ∗ foo830 ∗ foo466 ∗ foo816 ∗
  foo312 ∗ foo819 ∗ foo54 ∗ foo30 ∗ foo868 ∗ foo122 ∗ foo469 ∗ foo13 ∗ foo419 ∗ foo233 ∗
  foo294 ∗ foo189 ∗ foo250 ∗ foo275 ∗ foo577 ∗ foo258 ∗ foo281 ∗ foo273 ∗ foo401 ∗ foo711 ∗
  foo734 ∗ foo546 ∗ foo289 ∗ foo570 ∗ foo105 ∗ foo371 ∗ foo619 ∗ foo395 ∗ foo689 ∗ foo834 ∗
  foo399 ∗ foo416 ∗ foo572 ∗ foo571 ∗ foo247 ∗ foo212 ∗ foo665 ∗ foo777 ∗ foo661 ∗ foo375 ∗
  foo645 ∗ foo522 ∗ foo715 ∗ foo726 ∗ foo17 ∗ foo723 ∗ foo859 ∗ foo805 ∗ foo761 ∗ foo668 ∗
  foo508 ∗ foo847 ∗ foo771 ∗ foo511 ∗ foo3 ∗ foo144 ∗ foo564 ∗ foo557 ∗ foo554 ∗ foo354 ∗
  foo497 ∗ foo191 ∗ foo709 ∗ foo256 ∗ foo174 ∗ foo846 ∗ foo493 ∗ foo11 ∗ foo408 ∗ foo826 ∗
  foo488 ∗ foo207 ∗ foo39 ∗ foo210 ∗ foo896 ∗ foo402 ∗ foo503 ∗ foo224 ∗ foo83 ∗ foo781 ∗
  foo505 ∗ foo579 ∗ foo712 ∗ foo8 ∗ foo867 ∗ foo780 ∗ foo618 ∗ foo483 ∗ foo870 ∗ foo252 ∗
  foo242 ∗ foo832 ∗ foo504 ∗ foo236 ∗ foo67 ∗ foo283 ∗ foo429 ∗ foo620 ∗ foo165 ∗ foo150 ∗
  foo238 ∗ foo24 ∗ foo706 ∗ foo686 ∗ foo837 ∗ foo442 ∗ foo123 ∗ foo459 ∗ foo624 ∗ foo361 ∗
  foo516 ∗ foo298 ∗ foo538 ∗ foo308 ∗ foo576 ∗ foo360 ∗ foo76 ∗ foo778 ∗ foo580 ∗ foo388 ∗
  foo32 ∗ foo882 ∗ foo102 ∗ foo337 ∗ foo410 ∗ foo485 ∗ foo420 ∗ foo894 ∗ foo464 ∗ foo593 ∗
  foo55 ∗ foo470 ∗ foo155 ∗ foo324 ∗ foo794 ∗ foo628 ∗ foo267 ∗ foo626 ∗ foo681 ∗ foo183 ∗
  foo119 ∗ foo35 ∗ foo707 ∗ foo851 ∗ foo333 ∗ foo450 ∗ foo555 ∗ foo584 ∗ foo98 ∗ foo260 ∗
  foo87 ∗ foo481 ∗ foo759 ∗ foo185 ∗ foo422 ∗ foo888 ∗ foo287 ∗ foo537 ∗ foo512 ∗ foo244 ∗
  foo543 ∗ foo356 ∗ foo823 ∗ foo831 ∗ foo65 ∗ foo627 ∗ foo750 ∗ foo529 ∗ foo763 ∗ foo844 ∗
  foo213 ∗ foo339 ∗ foo382 ∗ foo766 ∗ foo474 ∗ foo338 ∗ foo677 ∗ foo520 ∗ foo451 ∗ foo845 ∗
  foo678 ∗ foo507 ∗ foo400 ∗ foo50 ∗ foo141 ∗ foo591 ∗ foo745 ∗ foo647 ∗ foo304 ∗ foo112 ∗
  foo900 ∗ foo204 ∗ foo323 ∗ foo695 ∗ foo164 ∗ foo147 ∗ foo239 ∗ foo156 ∗ foo366 ∗ foo130 ∗
  foo592 ∗ foo884 ∗ foo163 ∗ foo167 ∗ foo270 ∗ foo513 ∗ foo804 ∗ foo484 ∗ foo518 ∗ foo612 ∗
  foo145 ∗ foo856 ∗ foo59 ∗ foo223 ∗ foo817 ∗ foo89 ∗ foo891 ∗ foo74 ∗ foo812 ∗ foo53 ∗
  foo217 ∗ foo358 ∗ foo578 ∗ foo407 ∗ foo414 ∗ foo321 ∗ foo719 ∗ foo194 ∗ foo693 ∗ foo889 ∗
  foo568 ∗ foo773 ∗ foo502 ∗ foo625 ∗ foo43 ∗ foo660 ∗ foo461 ∗ foo650 ∗ foo201 ∗ foo722 ∗
  foo740 ∗ foo814 ∗ foo559 ∗ foo738 ∗ foo143 ∗ foo309 ∗ foo84 ∗ foo254 ∗ foo153 ∗ foo491 ∗
  foo720 ∗ foo385 ∗ foo237 ∗ foo456 ∗ foo349 ∗ foo468 ∗ foo676 ∗ foo692 ∗ foo492 ∗ foo251 ∗
  foo351 ∗ foo741 ∗ foo688 ∗ foo198 ∗ foo710 ∗ foo245 ∗ foo792 ∗ foo29 ∗ foo487 ∗ foo876 ∗
  foo800 ∗ foo216 ∗ foo460 ∗ foo510 ∗ foo498 ∗ foo809 ∗ foo299 ∗ foo815 ∗ foo193 ∗ foo187 ∗
  foo405 ∗ foo28 ∗ foo330 ∗ foo391 ∗ foo14 ∗ foo739 ∗ foo663 ∗ foo594 ∗ foo477 ∗ foo630 ∗
  foo499 ∗ foo883 ∗ foo166 ∗ foo756 ∗ foo66 ∗ foo517 ∗ foo433 ∗ foo142 ∗ foo656 ∗ foo621 ∗
  foo209 ∗ foo390 ∗ foo791 ∗ foo92 ∗ foo421 ∗ foo890 ∗ foo666 ∗ foo263 ∗ foo404 ∗ foo886 ∗
  foo297 ∗ foo38 ∗ foo384 ∗ foo789 ∗ foo225 ∗ foo758 ∗ foo248 ∗ foo359 ∗ foo857 ∗ foo176 ∗
  foo318 ∗ foo588 ∗ foo635 ∗ foo833 ∗ foo573 ∗ foo9 ∗ foo75 ∗ foo530 ∗ foo341 ∗ foo26 ∗
  foo329 ∗ foo437 ∗ foo380 ∗ foo631 ∗ foo765 ∗ foo170 ∗ foo350 ∗ foo427 ∗ foo45 ∗ foo139 ∗
  foo893 ∗ foo632 ∗ foo424 ∗ foo705 ∗ foo596 ∗ foo463 ∗ foo434 ∗ foo332 ∗ foo829 ∗ foo482 ∗
  foo20 ∗ foo291 ∗ foo94 ∗ foo649 ∗ foo561 ∗ foo614 ∗ foo749 ∗ foo699 ∗ foo523 ∗ foo90 ∗
  foo687 ∗ foo278 ∗ foo486 ∗ foo146 ∗ foo565 ∗ foo340 ∗ foo138 ∗ foo27 ∗ foo7 ∗ foo78 ∗
  foo600 ∗ foo221 ∗ foo47 ∗ foo257 ∗ foo574 ∗ foo46 ∗ foo342 ∗ foo228 ∗ foo262 ∗ foo872
abbrev rhs : hProp :=  foo82 ∗ foo722 ∗ foo472 ∗ foo723 ∗ foo53 ∗ foo607 ∗ foo862 ∗ foo709 ∗ foo819 ∗ foo49 ∗
  foo590 ∗ foo559 ∗ foo29 ∗ foo95 ∗ foo453 ∗ foo800 ∗ foo107 ∗ foo288 ∗ foo649 ∗ foo578 ∗
  foo786 ∗ foo492 ∗ foo143 ∗ foo114 ∗ foo891 ∗ foo615 ∗ foo774 ∗ foo699 ∗ foo540 ∗ foo13 ∗
  foo784 ∗ foo343 ∗ foo416 ∗ foo732 ∗ foo291 ∗ foo466 ∗ foo665 ∗ foo365 ∗ foo221 ∗ foo261 ∗
  foo327 ∗ foo15 ∗ foo611 ∗ foo793 ∗ foo122 ∗ foo805 ∗ foo864 ∗ foo610 ∗ foo135 ∗ foo511 ∗
  foo490 ∗ foo778 ∗ foo183 ∗ foo736 ∗ foo307 ∗ foo328 ∗ foo27 ∗ foo530 ∗ foo384 ∗ foo276 ∗
  foo879 ∗ foo656 ∗ foo707 ∗ foo537 ∗ foo480 ∗ foo155 ∗ foo811 ∗ foo660 ∗ foo820 ∗ foo495 ∗
  foo85 ∗ foo254 ∗ foo483 ∗ foo293 ∗ foo714 ∗ foo558 ∗ foo880 ∗ foo153 ∗ foo769 ∗ foo39 ∗
  foo592 ∗ foo640 ∗ foo366 ∗ foo831 ∗ foo803 ∗ foo431 ∗ foo835 ∗ foo534 ∗ foo120 ∗ foo158 ∗
  foo452 ∗ foo137 ∗ foo469 ∗ foo372 ∗ foo90 ∗ foo532 ∗ foo128 ∗ foo754 ∗ foo124 ∗ foo154 ∗
  foo394 ∗ foo494 ∗ foo318 ∗ foo325 ∗ foo591 ∗ foo32 ∗ foo202 ∗ foo895 ∗ foo11 ∗ foo641 ∗
  foo721 ∗ foo757 ∗ foo79 ∗ foo33 ∗ foo473 ∗ foo878 ∗ foo253 ∗ foo336 ∗ foo725 ∗ foo542 ∗
  foo36 ∗ foo555 ∗ foo867 ∗ foo672 ∗ foo843 ∗ foo52 ∗ foo10 ∗ foo210 ∗ foo743 ∗ foo55 ∗
  foo632 ∗ foo765 ∗ foo330 ∗ foo479 ∗ foo716 ∗ foo802 ∗ foo505 ∗ foo851 ∗ foo131 ∗ foo561 ∗
  foo249 ∗ foo436 ∗ foo177 ∗ foo312 ∗ foo23 ∗ foo661 ∗ foo836 ∗ foo191 ∗ foo498 ∗ foo405 ∗
  foo694 ∗ foo539 ∗ foo138 ∗ foo597 ∗ foo142 ∗ foo485 ∗ foo373 ∗ foo646 ∗ foo861 ∗ foo420 ∗
  foo749 ∗ foo594 ∗ foo576 ∗ foo522 ∗ foo614 ∗ foo761 ∗ foo845 ∗ foo760 ∗ foo242 ∗ foo855 ∗
  foo518 ∗ foo582 ∗ foo140 ∗ foo787 ∗ foo81 ∗ foo589 ∗ foo146 ∗ foo675 ∗ foo728 ∗ foo102 ∗
  foo553 ∗ foo634 ∗ foo840 ∗ foo227 ∗ foo94 ∗ foo579 ∗ foo289 ∗ foo258 ∗ foo523 ∗ foo395 ∗
  foo164 ∗ foo250 ∗ foo66 ∗ foo756 ∗ foo410 ∗ foo361 ∗ foo89 ∗ foo476 ∗ foo103 ∗ foo424 ∗
  foo565 ∗ foo125 ∗ foo868 ∗ foo572 ∗ foo750 ∗ foo68 ∗ foo386 ∗ foo493 ∗ foo833 ∗ foo822 ∗
  foo356 ∗ foo451 ∗ foo624 ∗ foo433 ∗ foo581 ∗ foo470 ∗ foo767 ∗ foo525 ∗ foo755 ∗ foo519 ∗
  foo504 ∗ foo844 ∗ foo251 ∗ foo735 ∗ foo176 ∗ foo259 ∗ foo808 ∗ foo546 ∗ foo551 ∗ foo266 ∗
  foo338 ∗ foo686 ∗ foo689 ∗ foo457 ∗ foo618 ∗ foo3 ∗ foo247 ∗ foo64 ∗ foo130 ∗ foo812 ∗
  foo499 ∗ foo474 ∗ foo333 ∗ foo402 ∗ foo418 ∗ foo229 ∗ foo512 ∗ foo501 ∗ foo616 ∗ foo222 ∗
  foo345 ∗ foo209 ∗ foo620 ∗ foo713 ∗ foo292 ∗ foo150 ∗ foo385 ∗ foo238 ∗ foo654 ∗ foo549 ∗
  foo295 ∗ foo45 ∗ foo772 ∗ foo277 ∗ foo16 ∗ foo6 ∗ foo816 ∗ foo777 ∗ foo711 ∗ foo151 ∗
  foo729 ∗ foo785 ∗ foo445 ∗ foo240 ∗ foo595 ∗ foo383 ∗ foo119 ∗ foo226 ∗ foo898 ∗ foo310 ∗
  foo627 ∗ foo456 ∗ foo397 ∗ foo14 ∗ foo631 ∗ foo662 ∗ foo284 ∗ foo83 ∗ foo40 ∗ foo706 ∗
  foo69 ∗ foo278 ∗ foo683 ∗ foo510 ∗ foo269 ∗ foo442 ∗ foo270 ∗ foo398 ∗ foo863 ∗ foo149 ∗
  foo781 ∗ foo857 ∗ foo783 ∗ foo807 ∗ foo392 ∗ foo443 ∗ foo737 ∗ foo813 ∗ foo747 ∗ foo320 ∗
  foo347 ∗ foo890 ∗ foo313 ∗ foo302 ∗ foo332 ∗ foo475 ∗ foo834 ∗ foo679 ∗ foo20 ∗ foo799 ∗
  foo613 ∗ foo127 ∗ foo463 ∗ foo882 ∗ foo282 ∗ foo17 ∗ foo296 ∗ foo438 ∗ foo870 ∗ foo462 ∗
  foo633 ∗ foo199 ∗ foo768 ∗ foo303 ∗ foo252 ∗ foo563 ∗ foo41 ∗ foo172 ∗ foo317 ∗ foo376 ∗
  foo745 ∗ foo780 ∗ foo552 ∗ foo570 ∗ foo78 ∗ foo804 ∗ foo842 ∗ foo290 ∗ foo763 ∗ foo529 ∗
  foo161 ∗ foo1 ∗ foo205 ∗ foo623 ∗ foo801 ∗ foo738 ∗ foo710 ∗ foo115 ∗ foo447 ∗ foo600 ∗
  foo389 ∗ foo265 ∗ foo61 ∗ foo690 ∗ foo602 ∗ foo264 ∗ foo733 ∗ foo188 ∗ foo818 ∗ foo571 ∗
  foo401 ∗ foo156 ∗ foo19 ∗ foo123 ∗ foo548 ∗ foo550 ∗ foo213 ∗ foo110 ∗ foo516 ∗ foo273 ∗
  foo758 ∗ foo668 ∗ foo77 ∗ foo887 ∗ foo669 ∗ foo236 ∗ foo206 ∗ foo423 ∗ foo680 ∗ foo285 ∗
  foo847 ∗ foo630 ∗ foo180 ∗ foo207 ∗ foo168 ∗ foo626 ∗ foo637 ∗ foo91 ∗ foo411 ∗ foo355 ∗
  foo350 ∗ foo4 ∗ foo621 ∗ foo873 ∗ foo889 ∗ foo688 ∗ foo316 ∗ foo408 ∗ foo419 ∗ foo377 ∗
  foo744 ∗ foo147 ∗ foo422 ∗ foo109 ∗ foo794 ∗ foo821 ∗ foo105 ∗ foo233 ∗ foo134 ∗ foo193 ∗
  foo145 ∗ foo667 ∗ foo766 ∗ foo47 ∗ foo650 ∗ foo214 ∗ foo658 ∗ foo850 ∗ foo489 ∗ foo759 ∗
  foo575 ∗ foo849 ∗ foo354 ∗ foo648 ∗ foo248 ∗ foo364 ∗ foo703 ∗ foo583 ∗ foo56 ∗ foo305 ∗
  foo43 ∗ foo742 ∗ foo62 ∗ foo564 ∗ foo773 ∗ foo212 ∗ foo200 ∗ foo337 ∗ foo848 ∗ foo113 ∗
  foo454 ∗ foo87 ∗ foo608 ∗ foo797 ∗ foo617 ∗ foo871 ∗ foo823 ∗ foo806 ∗ foo435 ∗ foo719 ∗
  foo340 ∗ foo287 ∗ foo487 ∗ foo464 ∗ foo671 ∗ foo619 ∗ foo342 ∗ foo239 ∗ foo260 ∗ foo584 ∗
  foo381 ∗ foo30 ∗ foo854 ∗ foo357 ∗ foo116 ∗ foo414 ∗ foo580 ∗ foo557 ∗ foo776 ∗ foo606 ∗
  foo605 ∗ foo24 ∗ foo704 ∗ foo228 ∗ foo118 ∗ foo390 ∗ foo573 ∗ foo9 ∗ foo217 ∗ foo535 ∗
  foo46 ∗ foo720 ∗ foo603 ∗ foo358 ∗ foo220 ∗ foo59 ∗ foo324 ∗ foo560 ∗ foo458 ∗ foo653 ∗
  foo329 ∗ foo770 ∗ foo852 ∗ foo545 ∗ foo263 ∗ foo883 ∗ foo230 ∗ foo160 ∗ foo244 ∗ foo275 ∗
  foo497 ∗ foo718 ∗ foo173 ∗ foo764 ∗ foo625 ∗ foo500 ∗ foo54 ∗ foo50 ∗ foo635 ∗ foo752 ∗
  foo601 ∗ foo170 ∗ foo96 ∗ foo826 ∗ foo526 ∗ foo300 ∗ foo304 ∗ foo198 ∗ foo272 ∗ foo126 ∗
  foo201 ∗ foo568 ∗ foo339 ∗ foo486 ∗ foo374 ∗ foo817 ∗ foo132 ∗ foo267 ∗ foo413 ∗ foo448 ∗
  foo593 ∗ foo399 ∗ foo179 ∗ foo60 ∗ foo2 ∗ foo827 ∗ foo645 ∗ foo612 ∗ foo655 ∗ foo166 ∗
  foo141 ∗ foo896 ∗ foo387 ∗ foo790 ∗ foo700 ∗ foo513 ∗ foo705 ∗ foo409 ∗ foo26 ∗ foo88 ∗
  foo262 ∗ foo508 ∗ foo541 ∗ foo245 ∗ foo396 ∗ foo203 ∗ foo367 ∗ foo76 ∗ foo884 ∗ foo331 ∗
  foo407 ∗ foo657 ∗ foo789 ∗ foo543 ∗ foo865 ∗ foo577 ∗ foo197 ∗ foo378 ∗ foo712 ∗ foo31 ∗
  foo144 ∗ foo417 ∗ foo319 ∗ foo741 ∗ foo241 ∗ foo391 ∗ foo567 ∗ foo321 ∗ foo404 ∗ foo899 ∗
  foo644 ∗ foo379 ∗ foo99 ∗ foo872 ∗ foo165 ∗ foo544 ∗ foo65 ∗ foo695 ∗ foo301 ∗ foo294 ∗
  foo455 ∗ foo638 ∗ foo121 ∗ foo72 ∗ foo375 ∗ foo461 ∗ foo12 ∗ foo860 ∗ foo311 ∗ foo256 ∗
  foo425 ∗ foo63 ∗ foo502 ∗ foo437 ∗ foo139 ∗ foo484 ∗ foo837 ∗ foo362 ∗ foo359 ∗ foo517 ∗
  foo875 ∗ foo900 ∗ foo315 ∗ foo520 ∗ foo159 ∗ foo428 ∗ foo599 ∗ foo157 ∗ foo676 ∗ foo369 ∗
  foo281 ∗ foo7 ∗ foo830 ∗ foo196 ∗ foo415 ∗ foo651 ∗ foo231 ∗ foo893 ∗ foo108 ∗ foo673 ∗
  foo524 ∗ foo279 ∗ foo538 ∗ foo441 ∗ foo566 ∗ foo467 ∗ foo491 ∗ foo246 ∗ foo775 ∗ foo434 ∗
  foo663 ∗ foo308 ∗ foo326 ∗ foo846 ∗ foo429 ∗ foo678 ∗ foo701 ∗ foo348 ∗ foo588 ∗ foo148 ∗
  foo708 ∗ foo444 ∗ foo283 ∗ foo874 ∗ foo556 ∗ foo554 ∗ foo334 ∗ foo370 ∗ foo886 ∗ foo692 ∗
  foo569 ∗ foo853 ∗ foo439 ∗ foo169 ∗ foo795 ∗ foo393 ∗ foo459 ∗ foo257 ∗ foo514 ∗ foo746 ∗
  foo111 ∗ foo194 ∗ foo482 ∗ foo86 ∗ foo647 ∗ foo112 ∗ foo5 ∗ foo528 ∗ foo352 ∗ foo481 ∗
  foo280 ∗ foo604 ∗ foo234 ∗ foo798 ∗ foo681 ∗ foo349 ∗ foo382 ∗ foo117 ∗ foo866 ∗ foo828 ∗
  foo751 ∗ foo642 ∗ foo421 ∗ foo693 ∗ foo271 ∗ foo403 ∗ foo670 ∗ foo585 ∗ foo536 ∗ foo762 ∗
  foo106 ∗ foo726 ∗ foo48 ∗ foo598 ∗ foo731 ∗ foo791 ∗ foo724 ∗ foo622 ∗ foo753 ∗ foo224 ∗
  foo98 ∗ foo21 ∗ foo323 ∗ foo643 ∗ foo237 ∗ foo717 ∗ foo218 ∗ foo216 ∗ foo809 ∗ foo684 ∗
  foo71 ∗ foo796 ∗ foo496 ∗ foo515 ∗ foo186 ∗ foo93 ∗ foo677 ∗ foo181 ∗ foo814 ∗ foo506 ∗
  foo652 ∗ foo782 ∗ foo488 ∗ foo37 ∗ foo858 ∗ foo426 ∗ foo748 ∗ foo596 ∗ foo696 ∗ foo771 ∗
  foo547 ∗ foo178 ∗ foo299 ∗ foo133 ∗ foo687 ∗ foo449 ∗ foo184 ∗ foo80 ∗ foo440 ∗ foo894 ∗
  foo460 ∗ foo430 ∗ foo351 ∗ foo100 ∗ foo162 ∗ foo51 ∗ foo839 ∗ foo70 ∗ foo691 ∗ foo586 ∗
  foo360 ∗ foo67 ∗ foo171 ∗ foo187 ∗ foo380 ∗ foo167 ∗ foo562 ∗ foo609 ∗ foo666 ∗ foo659 ∗
  foo235 ∗ foo309 ∗ foo346 ∗ foo243 ∗ foo190 ∗ foo788 ∗ foo104 ∗ foo400 ∗ foo876 ∗ foo468 ∗
  foo174 ∗ foo75 ∗ foo35 ∗ foo628 ∗ foo727 ∗ foo57 ∗ foo697 ∗ foo664 ∗ foo885 ∗ foo574 ∗
  foo225 ∗ foo189 ∗ foo824 ∗ foo25 ∗ foo129 ∗ foo195 ∗ foo888 ∗ foo477 ∗ foo471 ∗ foo674 ∗
  foo629 ∗ foo192 ∗ foo136 ∗ foo829 ∗ foo219 ∗ foo101 ∗ foo587 ∗ foo175 ∗ foo58 ∗ foo446 ∗
  foo892 ∗ foo97 ∗ foo527 ∗ foo792 ∗ foo478 ∗ foo22 ∗ foo371 ∗ foo18 ∗ foo92 ∗ foo639 ∗
  foo388 ∗ foo344 ∗ foo859 ∗ foo521 ∗ foo427 ∗ foo84 ∗ foo182 ∗ foo734 ∗ foo28 ∗ foo412 ∗
  foo838 ∗ foo740 ∗ foo685 ∗ foo531 ∗ foo533 ∗ foo322 ∗ foo832 ∗ foo406 ∗ foo42 ∗ foo163 ∗
  foo215 ∗ foo636 ∗ foo810 ∗ foo739 ∗ foo297 ∗ foo881 ∗ foo341 ∗ foo715 ∗ foo465 ∗ foo268 ∗
  foo363 ∗ foo286 ∗ foo877 ∗ foo450 ∗ foo779 ∗ foo223 ∗ foo368 ∗ foo73 ∗ foo841 ∗ foo503 ∗
  foo211 ∗ foo507 ∗ foo730 ∗ foo335 ∗ foo306 ∗ foo274 ∗ foo232 ∗ foo255 ∗ foo8 ∗ foo698 ∗
  foo44 ∗ foo856 ∗ foo204 ∗ foo74 ∗ foo825 ∗ foo314 ∗ foo298 ∗ foo38 ∗ foo682 ∗ foo509 ∗
  foo34 ∗ foo185 ∗ foo702 ∗ foo869 ∗ foo208 ∗ foo897 ∗ foo432 ∗ foo815 ∗ foo152 ∗ foo353


#time
lemma q900 :
   lhs ==> rhs
 :=
by
  unfold lhs
  unfold rhs
  start_time!
  xsimp'
  end_time!

/-
  start_time!
  xsimp'
  end_time!
-/
