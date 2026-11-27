module
public import C201Rows
public import NumericalEmitterChecking
@[expose] public section
/-! The input is the 3446-site register CFG decoded from a174c09945b5…, split
at the exact entry and exit ordinals of the changed AX block. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace C201.Literal
open NF192.Numerical NF192.Emitter
def pre0 : List Instruction := [
  .dec 8 2 1, .jump 10, .inc 0 3, .dec 0 7 4, .inc 8 5, .inc 6 6,
  .jump 3, .dec 6 10 8, .inc 0 9, .jump 7, .dec 8 18 11, .inc 7 12,
  .dec 6 14 13, .jump 17, .dec 7 17 15, .inc 6 16, .jump 14, .jump 10,
  .dec 7 21 19, .inc 8 20, .jump 18, .dec 6 24 22, .inc 3 23, .jump 21,
  .dec 8 32 25, .inc 7 26, .dec 6 28 27, .jump 31, .dec 7 31 29, .inc 6 30,
  .jump 28, .jump 24, .dec 7 35 33, .inc 8 34, .jump 32, .dec 6 38 36,
  .inc 4 37, .jump 35, .dec 3 3374 39, .dec 3 3326 40]

def pre : List Instruction := [pre0].flatten
def mid0 : List Instruction := [
  .dec 8 48 41, .inc 7 42, .dec 6 44 43, .jump 47, .dec 7 47 45, .inc 6 46,
  .jump 44, .jump 40, .dec 7 51 49, .inc 8 50, .jump 48, .dec 6 54 52,
  .inc 5 53, .jump 51, .dec 1 57 55, .inc 6 56, .jump 54, .dec 2 60 58,
  .inc 1 59, .jump 57, .dec 1 64 61, .inc 7 62, .inc 6 63, .jump 60,
  .dec 6 70 65, .inc 7 66, .dec 6 69 67, .inc 1 68, .jump 66, .jump 60,
  .dec 7 73 71, .inc 2 72, .jump 70, .dec 3 77 74, .inc 6 75, .inc 1 76,
  .jump 73, .dec 6 80 78, .inc 3 79, .jump 77, .dec 1 83 81, .inc 6 82,
  .jump 80, .dec 2 86 84, .inc 1 85, .jump 83, .dec 1 90 87, .inc 7 88]

def mid1 : List Instruction := [
  .inc 6 89, .jump 86, .dec 6 96 91, .inc 7 92, .dec 6 95 93, .inc 1 94,
  .jump 92, .jump 86, .dec 7 99 97, .inc 2 98, .jump 96, .dec 4 103 100,
  .inc 6 101, .inc 1 102, .jump 99, .dec 6 106 104, .inc 4 105, .jump 103,
  .dec 8 114 107, .inc 7 108, .dec 6 110 109, .jump 113, .dec 7 113 111, .inc 6 112,
  .jump 110, .jump 106, .dec 7 117 115, .inc 8 116, .jump 114, .dec 6 120 118,
  .inc 4 119, .jump 117, .dec 2 128 121, .inc 7 122, .dec 6 124 123, .jump 127,
  .dec 7 127 125, .inc 6 126, .jump 124, .jump 120, .dec 7 131 129, .inc 2 130,
  .jump 128, .dec 1 135 132, .inc 7 133, .inc 6 134, .jump 131, .dec 6 141 136]

def mid2 : List Instruction := [
  .inc 7 137, .dec 6 140 138, .inc 1 139, .jump 137, .jump 131, .dec 7 145 142,
  .inc 1 143, .inc 1 144, .jump 141, .dec 1 148 146, .inc 6 147, .jump 145,
  .dec 2 151 149, .inc 1 150, .jump 148, .dec 1 155 152, .inc 7 153, .inc 6 154,
  .jump 151, .dec 6 161 156, .inc 7 157, .dec 6 160 158, .inc 1 159, .jump 157,
  .jump 151, .dec 7 164 162, .inc 2 163, .jump 161, .dec 4 168 165, .inc 6 166,
  .inc 1 167, .jump 164, .dec 6 171 169, .inc 4 170, .jump 168, .dec 2 179 172,
  .inc 7 173, .dec 6 175 174, .jump 178, .dec 7 178 176, .inc 6 177, .jump 175,
  .jump 171, .dec 7 182 180, .inc 2 181, .jump 179, .dec 1 186 183, .inc 7 184]

def mid3 : List Instruction := [
  .inc 6 185, .jump 182, .dec 6 192 187, .inc 7 188, .dec 6 191 189, .inc 1 190,
  .jump 188, .jump 182, .dec 7 196 193, .inc 1 194, .inc 1 195, .jump 192,
  .dec 1 199 197, .inc 6 198, .jump 196, .dec 2 202 200, .inc 1 201, .jump 199,
  .dec 1 206 203, .inc 7 204, .inc 6 205, .jump 202, .dec 6 212 207, .inc 7 208,
  .dec 6 211 209, .inc 1 210, .jump 208, .jump 202, .dec 7 215 213, .inc 2 214,
  .jump 212, .dec 4 219 216, .inc 6 217, .inc 1 218, .jump 215, .dec 6 222 220,
  .inc 4 221, .jump 219, .dec 1 225 223, .inc 6 224, .jump 222, .dec 2 228 226,
  .inc 1 227, .jump 225, .dec 1 232 229, .inc 7 230, .inc 6 231, .jump 228]

def mid4 : List Instruction := [
  .dec 6 238 233, .inc 7 234, .dec 6 237 235, .inc 1 236, .jump 234, .jump 228,
  .dec 7 241 239, .inc 2 240, .jump 238, .dec 3 245 242, .inc 6 243, .inc 1 244,
  .jump 241, .dec 6 248 246, .inc 3 247, .jump 245, .dec 2 256 249, .inc 7 250,
  .dec 6 252 251, .jump 255, .dec 7 255 253, .inc 6 254, .jump 252, .jump 248,
  .dec 7 259 257, .inc 2 258, .jump 256, .dec 1 263 260, .inc 7 261, .inc 6 262,
  .jump 259, .dec 6 269 264, .inc 7 265, .dec 6 268 266, .inc 1 267, .jump 265,
  .jump 259, .dec 7 273 270, .inc 1 271, .inc 1 272, .jump 269, .dec 1 276 274,
  .inc 6 275, .jump 273, .dec 2 279 277, .inc 1 278, .jump 276, .dec 1 283 280]

def mid5 : List Instruction := [
  .inc 7 281, .inc 6 282, .jump 279, .dec 6 289 284, .inc 7 285, .dec 6 288 286,
  .inc 1 287, .jump 285, .jump 279, .dec 7 292 290, .inc 2 291, .jump 289,
  .dec 5 296 293, .inc 6 294, .inc 1 295, .jump 292, .dec 6 299 297, .inc 5 298,
  .jump 296, .dec 1 302 300, .inc 6 301, .jump 299, .dec 2 305 303, .inc 1 304,
  .jump 302, .dec 1 309 306, .inc 7 307, .inc 6 308, .jump 305, .dec 6 315 310,
  .inc 7 311, .dec 6 314 312, .inc 1 313, .jump 311, .jump 305, .dec 7 318 316,
  .inc 2 317, .jump 315, .dec 3 322 319, .inc 6 320, .inc 1 321, .jump 318,
  .dec 6 325 323, .inc 3 324, .jump 322, .dec 2 333 326, .inc 7 327, .dec 6 329 328]

def mid6 : List Instruction := [
  .jump 332, .dec 7 332 330, .inc 6 331, .jump 329, .jump 325, .dec 7 336 334,
  .inc 2 335, .jump 333, .dec 1 340 337, .inc 7 338, .inc 6 339, .jump 336,
  .dec 6 346 341, .inc 7 342, .dec 6 345 343, .inc 1 344, .jump 342, .jump 336,
  .dec 7 350 347, .inc 1 348, .inc 1 349, .jump 346, .dec 2 358 351, .inc 7 352,
  .dec 6 354 353, .jump 357, .dec 7 357 355, .inc 6 356, .jump 354, .jump 350,
  .dec 7 361 359, .inc 2 360, .jump 358, .dec 1 365 362, .inc 7 363, .inc 6 364,
  .jump 361, .dec 6 371 366, .inc 7 367, .dec 6 370 368, .inc 1 369, .jump 367,
  .jump 361, .dec 7 375 372, .inc 1 373, .inc 1 374, .jump 371, .dec 2 383 376]

def mid7 : List Instruction := [
  .inc 7 377, .dec 6 379 378, .jump 382, .dec 7 382 380, .inc 6 381, .jump 379,
  .jump 375, .dec 7 386 384, .inc 2 385, .jump 383, .dec 1 390 387, .inc 7 388,
  .inc 6 389, .jump 386, .dec 6 396 391, .inc 7 392, .dec 6 395 393, .inc 1 394,
  .jump 392, .jump 386, .dec 7 400 397, .inc 1 398, .inc 1 399, .jump 396,
  .dec 1 403 401, .inc 6 402, .jump 400, .dec 2 406 404, .inc 1 405, .jump 403,
  .dec 1 410 407, .inc 7 408, .inc 6 409, .jump 406, .dec 6 416 411, .inc 7 412,
  .dec 6 415 413, .inc 1 414, .jump 412, .jump 406, .dec 7 419 417, .inc 2 418,
  .jump 416, .dec 4 423 420, .inc 6 421, .inc 1 422, .jump 419, .dec 6 426 424]

def mid8 : List Instruction := [
  .inc 4 425, .jump 423, .dec 1 429 427, .inc 6 428, .jump 426, .dec 2 432 430,
  .inc 1 431, .jump 429, .dec 1 436 433, .inc 7 434, .inc 6 435, .jump 432,
  .dec 6 442 437, .inc 7 438, .dec 6 441 439, .inc 1 440, .jump 438, .jump 432,
  .dec 7 445 443, .inc 2 444, .jump 442, .dec 5 449 446, .inc 6 447, .inc 1 448,
  .jump 445, .dec 6 452 450, .inc 5 451, .jump 449, .dec 2 460 453, .inc 7 454,
  .dec 6 456 455, .jump 459, .dec 7 459 457, .inc 6 458, .jump 456, .jump 452,
  .dec 7 463 461, .inc 2 462, .jump 460, .dec 1 467 464, .inc 7 465, .inc 6 466,
  .jump 463, .dec 6 473 468, .inc 7 469, .dec 6 472 470, .inc 1 471, .jump 469]

def mid9 : List Instruction := [
  .jump 463, .dec 7 477 474, .inc 1 475, .inc 1 476, .jump 473, .inc 1 478,
  .dec 1 481 479, .inc 6 480, .jump 478, .dec 2 484 482, .inc 1 483, .jump 481,
  .dec 1 488 485, .inc 7 486, .inc 6 487, .jump 484, .dec 6 494 489, .inc 7 490,
  .dec 6 493 491, .inc 1 492, .jump 490, .jump 484, .dec 7 497 495, .inc 2 496,
  .jump 494, .dec 5 501 498, .inc 6 499, .inc 1 500, .jump 497, .dec 6 504 502,
  .inc 5 503, .jump 501, .dec 2 512 505, .inc 7 506, .dec 6 508 507, .jump 511,
  .dec 7 511 509, .inc 6 510, .jump 508, .jump 504, .dec 7 515 513, .inc 2 514,
  .jump 512, .dec 1 519 516, .inc 7 517, .inc 6 518, .jump 515, .dec 6 525 520]

def mid10 : List Instruction := [
  .inc 7 521, .dec 6 524 522, .inc 1 523, .jump 521, .jump 515, .dec 7 529 526,
  .inc 1 527, .inc 1 528, .jump 525, .inc 1 530, .dec 1 533 531, .inc 6 532,
  .jump 530, .dec 2 536 534, .inc 1 535, .jump 533, .dec 1 540 537, .inc 7 538,
  .inc 6 539, .jump 536, .dec 6 546 541, .inc 7 542, .dec 6 545 543, .inc 1 544,
  .jump 542, .jump 536, .dec 7 549 547, .inc 2 548, .jump 546, .inc 1 550,
  .dec 1 553 551, .inc 6 552, .jump 550, .dec 2 556 554, .inc 1 555, .jump 553,
  .dec 1 560 557, .inc 7 558, .inc 6 559, .jump 556, .dec 6 566 561, .inc 7 562,
  .dec 6 565 563, .inc 1 564, .jump 562, .jump 556, .dec 7 569 567, .inc 2 568]

def mid11 : List Instruction := [
  .jump 566, .dec 1 572 570, .inc 6 571, .jump 569, .dec 2 575 573, .inc 1 574,
  .jump 572, .dec 1 579 576, .inc 7 577, .inc 6 578, .jump 575, .dec 6 585 580,
  .inc 7 581, .dec 6 584 582, .inc 1 583, .jump 581, .jump 575, .dec 7 588 586,
  .inc 2 587, .jump 585, .dec 4 592 589, .inc 6 590, .inc 1 591, .jump 588,
  .dec 6 595 593, .inc 4 594, .jump 592, .dec 2 603 596, .inc 7 597, .dec 6 599 598,
  .jump 602, .dec 7 602 600, .inc 6 601, .jump 599, .jump 595, .dec 7 606 604,
  .inc 2 605, .jump 603, .dec 1 610 607, .inc 7 608, .inc 6 609, .jump 606,
  .dec 6 616 611, .inc 7 612, .dec 6 615 613, .inc 1 614, .jump 612, .jump 606]

def mid12 : List Instruction := [
  .dec 7 620 617, .inc 1 618, .inc 1 619, .jump 616, .inc 1 621, .dec 1 624 622,
  .inc 6 623, .jump 621, .dec 2 627 625, .inc 1 626, .jump 624, .dec 1 631 628,
  .inc 7 629, .inc 6 630, .jump 627, .dec 6 637 632, .inc 7 633, .dec 6 636 634,
  .inc 1 635, .jump 633, .jump 627, .dec 7 640 638, .inc 2 639, .jump 637,
  .dec 5 644 641, .inc 6 642, .inc 1 643, .jump 640, .dec 6 647 645, .inc 5 646,
  .jump 644, .dec 2 655 648, .inc 7 649, .dec 6 651 650, .jump 654, .dec 7 654 652,
  .inc 6 653, .jump 651, .jump 647, .dec 7 658 656, .inc 2 657, .jump 655,
  .dec 1 662 659, .inc 7 660, .inc 6 661, .jump 658, .dec 6 668 663, .inc 7 664]

def mid13 : List Instruction := [
  .dec 6 667 665, .inc 1 666, .jump 664, .jump 658, .dec 7 672 669, .inc 1 670,
  .inc 1 671, .jump 668, .inc 1 673, .dec 2 681 674, .inc 7 675, .dec 6 677 676,
  .jump 680, .dec 7 680 678, .inc 6 679, .jump 677, .jump 673, .dec 7 684 682,
  .inc 2 683, .jump 681, .dec 1 688 685, .inc 7 686, .inc 6 687, .jump 684,
  .dec 6 694 689, .inc 7 690, .dec 6 693 691, .inc 1 692, .jump 690, .jump 684,
  .dec 7 698 695, .inc 1 696, .inc 1 697, .jump 694, .inc 1 699, .dec 2 707 700,
  .inc 7 701, .dec 6 703 702, .jump 706, .dec 7 706 704, .inc 6 705, .jump 703,
  .jump 699, .dec 7 710 708, .inc 2 709, .jump 707, .dec 1 714 711, .inc 7 712]

def mid14 : List Instruction := [
  .inc 6 713, .jump 710, .dec 6 720 715, .inc 7 716, .dec 6 719 717, .inc 1 718,
  .jump 716, .jump 710, .dec 7 724 721, .inc 1 722, .inc 1 723, .jump 720,
  .dec 1 727 725, .inc 6 726, .jump 724, .dec 2 730 728, .inc 1 729, .jump 727,
  .dec 1 734 731, .inc 7 732, .inc 6 733, .jump 730, .dec 6 740 735, .inc 7 736,
  .dec 6 739 737, .inc 1 738, .jump 736, .jump 730, .dec 7 743 741, .inc 2 742,
  .jump 740, .dec 3 747 744, .inc 6 745, .inc 1 746, .jump 743, .dec 6 750 748,
  .inc 3 749, .jump 747, .dec 1 753 751, .inc 6 752, .jump 750, .dec 2 756 754,
  .inc 1 755, .jump 753, .dec 1 760 757, .inc 7 758, .inc 6 759, .jump 756]

def mid15 : List Instruction := [
  .dec 6 766 761, .inc 7 762, .dec 6 765 763, .inc 1 764, .jump 762, .jump 756,
  .dec 7 769 767, .inc 2 768, .jump 766, .dec 5 773 770, .inc 6 771, .inc 1 772,
  .jump 769, .dec 6 776 774, .inc 5 775, .jump 773, .dec 2 784 777, .inc 7 778,
  .dec 6 780 779, .jump 783, .dec 7 783 781, .inc 6 782, .jump 780, .jump 776,
  .dec 7 787 785, .inc 2 786, .jump 784, .dec 1 791 788, .inc 7 789, .inc 6 790,
  .jump 787, .dec 6 797 792, .inc 7 793, .dec 6 796 794, .inc 1 795, .jump 793,
  .jump 787, .dec 7 801 798, .inc 1 799, .inc 1 800, .jump 797, .inc 1 802,
  .dec 1 805 803, .inc 6 804, .jump 802, .dec 2 808 806, .inc 1 807, .jump 805]

def mid16 : List Instruction := [
  .dec 1 812 809, .inc 7 810, .inc 6 811, .jump 808, .dec 6 818 813, .inc 7 814,
  .dec 6 817 815, .inc 1 816, .jump 814, .jump 808, .dec 7 821 819, .inc 2 820,
  .jump 818, .dec 4 825 822, .inc 6 823, .inc 1 824, .jump 821, .dec 6 828 826,
  .inc 4 827, .jump 825, .dec 1 831 829, .inc 6 830, .jump 828, .dec 2 834 832,
  .inc 1 833, .jump 831, .dec 1 838 835, .inc 7 836, .inc 6 837, .jump 834,
  .dec 6 844 839, .inc 7 840, .dec 6 843 841, .inc 1 842, .jump 840, .jump 834,
  .dec 7 847 845, .inc 2 846, .jump 844, .dec 3 851 848, .inc 6 849, .inc 1 850,
  .jump 847, .dec 6 854 852, .inc 3 853, .jump 851, .dec 2 862 855, .inc 7 856]

def mid17 : List Instruction := [
  .dec 6 858 857, .jump 861, .dec 7 861 859, .inc 6 860, .jump 858, .jump 854,
  .dec 7 865 863, .inc 2 864, .jump 862, .dec 1 869 866, .inc 7 867, .inc 6 868,
  .jump 865, .dec 6 875 870, .inc 7 871, .dec 6 874 872, .inc 1 873, .jump 871,
  .jump 865, .dec 7 879 876, .inc 1 877, .inc 1 878, .jump 875, .inc 1 880,
  .dec 1 883 881, .inc 6 882, .jump 880, .dec 2 886 884, .inc 1 885, .jump 883,
  .dec 1 890 887, .inc 7 888, .inc 6 889, .jump 886, .dec 6 896 891, .inc 7 892,
  .dec 6 895 893, .inc 1 894, .jump 892, .jump 886, .dec 7 899 897, .inc 2 898,
  .jump 896, .dec 4 903 900, .inc 6 901, .inc 1 902, .jump 899, .dec 6 906 904]

def mid18 : List Instruction := [
  .inc 4 905, .jump 903, .dec 1 909 907, .inc 6 908, .jump 906, .dec 2 912 910,
  .inc 1 911, .jump 909, .dec 1 916 913, .inc 7 914, .inc 6 915, .jump 912,
  .dec 6 922 917, .inc 7 918, .dec 6 921 919, .inc 1 920, .jump 918, .jump 912,
  .dec 7 925 923, .inc 2 924, .jump 922, .dec 5 929 926, .inc 6 927, .inc 1 928,
  .jump 925, .dec 6 932 930, .inc 5 931, .jump 929, .dec 2 940 933, .inc 7 934,
  .dec 6 936 935, .jump 939, .dec 7 939 937, .inc 6 938, .jump 936, .jump 932,
  .dec 7 943 941, .inc 2 942, .jump 940, .dec 1 947 944, .inc 7 945, .inc 6 946,
  .jump 943, .dec 6 953 948, .inc 7 949, .dec 6 952 950, .inc 1 951, .jump 949]

def mid19 : List Instruction := [
  .jump 943, .dec 7 957 954, .inc 1 955, .inc 1 956, .jump 953, .inc 1 958,
  .dec 2 966 959, .inc 7 960, .dec 6 962 961, .jump 965, .dec 7 965 963, .inc 6 964,
  .jump 962, .jump 958, .dec 7 969 967, .inc 2 968, .jump 966, .dec 1 973 970,
  .inc 7 971, .inc 6 972, .jump 969, .dec 6 979 974, .inc 7 975, .dec 6 978 976,
  .inc 1 977, .jump 975, .jump 969, .dec 7 983 980, .inc 1 981, .inc 1 982,
  .jump 979, .inc 1 984, .dec 2 992 985, .inc 7 986, .dec 6 988 987, .jump 991,
  .dec 7 991 989, .inc 6 990, .jump 988, .jump 984, .dec 7 995 993, .inc 2 994,
  .jump 992, .dec 1 999 996, .inc 7 997, .inc 6 998, .jump 995, .dec 6 1005 1000]

def mid20 : List Instruction := [
  .inc 7 1001, .dec 6 1004 1002, .inc 1 1003, .jump 1001, .jump 995, .dec 7 1009 1006,
  .inc 1 1007, .inc 1 1008, .jump 1005, .dec 1 1012 1010, .inc 6 1011, .jump 1009,
  .dec 2 1015 1013, .inc 1 1014, .jump 1012, .dec 1 1019 1016, .inc 7 1017, .inc 6 1018,
  .jump 1015, .dec 6 1025 1020, .inc 7 1021, .dec 6 1024 1022, .inc 1 1023, .jump 1021,
  .jump 1015, .dec 7 1028 1026, .inc 2 1027, .jump 1025, .dec 5 1032 1029, .inc 6 1030,
  .inc 1 1031, .jump 1028, .dec 6 1035 1033, .inc 5 1034, .jump 1032, .dec 1 1038 1036,
  .inc 6 1037, .jump 1035, .dec 2 1041 1039, .inc 1 1040, .jump 1038, .dec 1 1045 1042,
  .inc 7 1043, .inc 6 1044, .jump 1041, .dec 6 1051 1046, .inc 7 1047, .dec 6 1050 1048]

def mid21 : List Instruction := [
  .inc 1 1049, .jump 1047, .jump 1041, .dec 7 1054 1052, .inc 2 1053, .jump 1051,
  .dec 5 1058 1055, .inc 6 1056, .inc 1 1057, .jump 1054, .dec 6 1061 1059, .inc 5 1060,
  .jump 1058, .dec 2 1069 1062, .inc 7 1063, .dec 6 1065 1064, .jump 1068, .dec 7 1068 1066,
  .inc 6 1067, .jump 1065, .jump 1061, .dec 7 1072 1070, .inc 2 1071, .jump 1069,
  .dec 1 1076 1073, .inc 7 1074, .inc 6 1075, .jump 1072, .dec 6 1082 1077, .inc 7 1078,
  .dec 6 1081 1079, .inc 1 1080, .jump 1078, .jump 1072, .dec 7 1086 1083, .inc 1 1084,
  .inc 1 1085, .jump 1082, .inc 1 1087, .inc 1 1088, .dec 1 1091 1089, .inc 6 1090,
  .jump 1088, .dec 2 1094 1092, .inc 1 1093, .jump 1091, .dec 1 1098 1095, .inc 7 1096]

def mid22 : List Instruction := [
  .inc 6 1097, .jump 1094, .dec 6 1104 1099, .inc 7 1100, .dec 6 1103 1101, .inc 1 1102,
  .jump 1100, .jump 1094, .dec 7 1107 1105, .inc 2 1106, .jump 1104, .dec 4 1111 1108,
  .inc 6 1109, .inc 1 1110, .jump 1107, .dec 6 1114 1112, .inc 4 1113, .jump 1111,
  .dec 2 1122 1115, .inc 7 1116, .dec 6 1118 1117, .jump 1121, .dec 7 1121 1119, .inc 6 1120,
  .jump 1118, .jump 1114, .dec 7 1125 1123, .inc 2 1124, .jump 1122, .dec 1 1129 1126,
  .inc 7 1127, .inc 6 1128, .jump 1125, .dec 6 1135 1130, .inc 7 1131, .dec 6 1134 1132,
  .inc 1 1133, .jump 1131, .jump 1125, .dec 7 1139 1136, .inc 1 1137, .inc 1 1138,
  .jump 1135, .inc 1 1140, .dec 1 1143 1141, .inc 6 1142, .jump 1140, .dec 2 1146 1144]

def mid23 : List Instruction := [
  .inc 1 1145, .jump 1143, .dec 1 1150 1147, .inc 7 1148, .inc 6 1149, .jump 1146,
  .dec 6 1156 1151, .inc 7 1152, .dec 6 1155 1153, .inc 1 1154, .jump 1152, .jump 1146,
  .dec 7 1159 1157, .inc 2 1158, .jump 1156, .dec 5 1163 1160, .inc 6 1161, .inc 1 1162,
  .jump 1159, .dec 6 1166 1164, .inc 5 1165, .jump 1163, .dec 2 1174 1167, .inc 7 1168,
  .dec 6 1170 1169, .jump 1173, .dec 7 1173 1171, .inc 6 1172, .jump 1170, .jump 1166,
  .dec 7 1177 1175, .inc 2 1176, .jump 1174, .dec 1 1181 1178, .inc 7 1179, .inc 6 1180,
  .jump 1177, .dec 6 1187 1182, .inc 7 1183, .dec 6 1186 1184, .inc 1 1185, .jump 1183,
  .jump 1177, .dec 7 1191 1188, .inc 1 1189, .inc 1 1190, .jump 1187, .inc 1 1192]

def mid24 : List Instruction := [
  .dec 1 1195 1193, .inc 6 1194, .jump 1192, .dec 2 1198 1196, .inc 1 1197, .jump 1195,
  .dec 1 1202 1199, .inc 7 1200, .inc 6 1201, .jump 1198, .dec 6 1208 1203, .inc 7 1204,
  .dec 6 1207 1205, .inc 1 1206, .jump 1204, .jump 1198, .dec 7 1211 1209, .inc 2 1210,
  .jump 1208, .dec 4 1215 1212, .inc 6 1213, .inc 1 1214, .jump 1211, .dec 6 1218 1216,
  .inc 4 1217, .jump 1215, .dec 1 1221 1219, .inc 6 1220, .jump 1218, .dec 2 1224 1222,
  .inc 1 1223, .jump 1221, .dec 1 1228 1225, .inc 7 1226, .inc 6 1227, .jump 1224,
  .dec 6 1234 1229, .inc 7 1230, .dec 6 1233 1231, .inc 1 1232, .jump 1230, .jump 1224,
  .dec 7 1237 1235, .inc 2 1236, .jump 1234, .dec 3 1241 1238, .inc 6 1239, .inc 1 1240]

def mid25 : List Instruction := [
  .jump 1237, .dec 6 1244 1242, .inc 3 1243, .jump 1241, .dec 2 1252 1245, .inc 7 1246,
  .dec 6 1248 1247, .jump 1251, .dec 7 1251 1249, .inc 6 1250, .jump 1248, .jump 1244,
  .dec 7 1255 1253, .inc 2 1254, .jump 1252, .dec 1 1259 1256, .inc 7 1257, .inc 6 1258,
  .jump 1255, .dec 6 1265 1260, .inc 7 1261, .dec 6 1264 1262, .inc 1 1263, .jump 1261,
  .jump 1255, .dec 7 1269 1266, .inc 1 1267, .inc 1 1268, .jump 1265, .inc 1 1270,
  .dec 1 1273 1271, .inc 6 1272, .jump 1270, .dec 2 1276 1274, .inc 1 1275, .jump 1273,
  .dec 1 1280 1277, .inc 7 1278, .inc 6 1279, .jump 1276, .dec 6 1286 1281, .inc 7 1282,
  .dec 6 1285 1283, .inc 1 1284, .jump 1282, .jump 1276, .dec 7 1289 1287, .inc 2 1288]

def mid26 : List Instruction := [
  .jump 1286, .dec 3 1293 1290, .inc 6 1291, .inc 1 1292, .jump 1289, .dec 6 1296 1294,
  .inc 3 1295, .jump 1293, .dec 1 1299 1297, .inc 6 1298, .jump 1296, .dec 2 1302 1300,
  .inc 1 1301, .jump 1299, .dec 1 1306 1303, .inc 7 1304, .inc 6 1305, .jump 1302,
  .dec 6 1312 1307, .inc 7 1308, .dec 6 1311 1309, .inc 1 1310, .jump 1308, .jump 1302,
  .dec 7 1315 1313, .inc 2 1314, .jump 1312, .dec 5 1319 1316, .inc 6 1317, .inc 1 1318,
  .jump 1315, .dec 6 1322 1320, .inc 5 1321, .jump 1319, .dec 2 1330 1323, .inc 7 1324,
  .dec 6 1326 1325, .jump 1329, .dec 7 1329 1327, .inc 6 1328, .jump 1326, .jump 1322,
  .dec 7 1333 1331, .inc 2 1332, .jump 1330, .dec 1 1337 1334, .inc 7 1335, .inc 6 1336]

def mid27 : List Instruction := [
  .jump 1333, .dec 6 1343 1338, .inc 7 1339, .dec 6 1342 1340, .inc 1 1341, .jump 1339,
  .jump 1333, .dec 7 1347 1344, .inc 1 1345, .inc 1 1346, .jump 1343, .inc 1 1348,
  .dec 1 1351 1349, .inc 6 1350, .jump 1348, .dec 2 1354 1352, .inc 1 1353, .jump 1351,
  .dec 1 1358 1355, .inc 7 1356, .inc 6 1357, .jump 1354, .dec 6 1364 1359, .inc 7 1360,
  .dec 6 1363 1361, .inc 1 1362, .jump 1360, .jump 1354, .dec 7 1367 1365, .inc 2 1366,
  .jump 1364, .dec 4 1371 1368, .inc 6 1369, .inc 1 1370, .jump 1367, .dec 6 1374 1372,
  .inc 4 1373, .jump 1371, .dec 1 1377 1375, .inc 6 1376, .jump 1374, .dec 2 1380 1378,
  .inc 1 1379, .jump 1377, .dec 1 1384 1381, .inc 7 1382, .inc 6 1383, .jump 1380]

def mid28 : List Instruction := [
  .dec 6 1390 1385, .inc 7 1386, .dec 6 1389 1387, .inc 1 1388, .jump 1386, .jump 1380,
  .dec 7 1393 1391, .inc 2 1392, .jump 1390, .dec 5 1397 1394, .inc 6 1395, .inc 1 1396,
  .jump 1393, .dec 6 1400 1398, .inc 5 1399, .jump 1397, .dec 2 1408 1401, .inc 7 1402,
  .dec 6 1404 1403, .jump 1407, .dec 7 1407 1405, .inc 6 1406, .jump 1404, .jump 1400,
  .dec 7 1411 1409, .inc 2 1410, .jump 1408, .dec 1 1415 1412, .inc 7 1413, .inc 6 1414,
  .jump 1411, .dec 6 1421 1416, .inc 7 1417, .dec 6 1420 1418, .inc 1 1419, .jump 1417,
  .jump 1411, .dec 7 1425 1422, .inc 1 1423, .inc 1 1424, .jump 1421, .inc 1 1426,
  .dec 2 1434 1427, .inc 7 1428, .dec 6 1430 1429, .jump 1433, .dec 7 1433 1431, .inc 6 1432]

def mid29 : List Instruction := [
  .jump 1430, .jump 1426, .dec 7 1437 1435, .inc 2 1436, .jump 1434, .dec 1 1441 1438,
  .inc 7 1439, .inc 6 1440, .jump 1437, .dec 6 1447 1442, .inc 7 1443, .dec 6 1446 1444,
  .inc 1 1445, .jump 1443, .jump 1437, .dec 7 1451 1448, .inc 1 1449, .inc 1 1450,
  .jump 1447, .inc 1 1452, .dec 2 1460 1453, .inc 7 1454, .dec 6 1456 1455, .jump 1459,
  .dec 7 1459 1457, .inc 6 1458, .jump 1456, .jump 1452, .dec 7 1463 1461, .inc 2 1462,
  .jump 1460, .dec 1 1467 1464, .inc 7 1465, .inc 6 1466, .jump 1463, .dec 6 1473 1468,
  .inc 7 1469, .dec 6 1472 1470, .inc 1 1471, .jump 1469, .jump 1463, .dec 7 1477 1474,
  .inc 1 1475, .inc 1 1476, .jump 1473, .dec 1 1480 1478, .inc 6 1479, .jump 1477]

def mid30 : List Instruction := [
  .dec 2 1483 1481, .inc 1 1482, .jump 1480, .dec 1 1487 1484, .inc 7 1485, .inc 6 1486,
  .jump 1483, .dec 6 1493 1488, .inc 7 1489, .dec 6 1492 1490, .inc 1 1491, .jump 1489,
  .jump 1483, .dec 7 1496 1494, .inc 2 1495, .jump 1493, .inc 1 1497, .inc 1 1498,
  .inc 1 1499, .dec 1 1502 1500, .inc 6 1501, .jump 1499, .dec 2 1505 1503, .inc 1 1504,
  .jump 1502, .dec 1 1509 1506, .inc 7 1507, .inc 6 1508, .jump 1505, .dec 6 1515 1510,
  .inc 7 1511, .dec 6 1514 1512, .inc 1 1513, .jump 1511, .jump 1505, .dec 7 1518 1516,
  .inc 2 1517, .jump 1515, .inc 1 1519, .inc 1 1520, .inc 1 1521, .dec 1 1524 1522,
  .inc 6 1523, .jump 1521, .dec 2 1527 1525, .inc 1 1526, .jump 1524, .dec 1 1531 1528]

def mid31 : List Instruction := [
  .inc 7 1529, .inc 6 1530, .jump 1527, .dec 6 1537 1532, .inc 7 1533, .dec 6 1536 1534,
  .inc 1 1535, .jump 1533, .jump 1527, .dec 7 1540 1538, .inc 2 1539, .jump 1537,
  .dec 4 1544 1541, .inc 6 1542, .inc 1 1543, .jump 1540, .dec 6 1547 1545, .inc 4 1546,
  .jump 1544, .dec 2 1555 1548, .inc 7 1549, .dec 6 1551 1550, .jump 1554, .dec 7 1554 1552,
  .inc 6 1553, .jump 1551, .jump 1547, .dec 7 1558 1556, .inc 2 1557, .jump 1555,
  .dec 1 1562 1559, .inc 7 1560, .inc 6 1561, .jump 1558, .dec 6 1568 1563, .inc 7 1564,
  .dec 6 1567 1565, .inc 1 1566, .jump 1564, .jump 1558, .dec 7 1572 1569, .inc 1 1570,
  .inc 1 1571, .jump 1568, .inc 1 1573, .dec 2 1581 1574, .inc 7 1575, .dec 6 1577 1576]

def mid32 : List Instruction := [
  .jump 1580, .dec 7 1580 1578, .inc 6 1579, .jump 1577, .jump 1573, .dec 7 1584 1582,
  .inc 2 1583, .jump 1581, .dec 1 1588 1585, .inc 7 1586, .inc 6 1587, .jump 1584,
  .dec 6 1594 1589, .inc 7 1590, .dec 6 1593 1591, .inc 1 1592, .jump 1590, .jump 1584,
  .dec 7 1598 1595, .inc 1 1596, .inc 1 1597, .jump 1594, .inc 1 1599, .dec 1 1602 1600,
  .inc 6 1601, .jump 1599, .dec 2 1605 1603, .inc 1 1604, .jump 1602, .dec 1 1609 1606,
  .inc 7 1607, .inc 6 1608, .jump 1605, .dec 6 1615 1610, .inc 7 1611, .dec 6 1614 1612,
  .inc 1 1613, .jump 1611, .jump 1605, .dec 7 1618 1616, .inc 2 1617, .jump 1615,
  .dec 2 1626 1619, .inc 7 1620, .dec 6 1622 1621, .jump 1625, .dec 7 1625 1623, .inc 6 1624]

def mid33 : List Instruction := [
  .jump 1622, .jump 1618, .dec 7 1629 1627, .inc 2 1628, .jump 1626, .dec 1 1633 1630,
  .inc 7 1631, .inc 6 1632, .jump 1629, .dec 6 1639 1634, .inc 7 1635, .dec 6 1638 1636,
  .inc 1 1637, .jump 1635, .jump 1629, .dec 7 1643 1640, .inc 1 1641, .inc 1 1642,
  .jump 1639, .inc 1 1644, .dec 1 1647 1645, .inc 6 1646, .jump 1644, .dec 2 1650 1648,
  .inc 1 1649, .jump 1647, .dec 1 1654 1651, .inc 7 1652, .inc 6 1653, .jump 1650,
  .dec 6 1660 1655, .inc 7 1656, .dec 6 1659 1657, .inc 1 1658, .jump 1656, .jump 1650,
  .dec 7 1663 1661, .inc 2 1662, .jump 1660, .inc 1 1664, .inc 1 1665, .inc 1 1666,
  .dec 1 1669 1667, .inc 6 1668, .jump 1666, .dec 2 1672 1670, .inc 1 1671, .jump 1669]

def mid34 : List Instruction := [
  .dec 1 1676 1673, .inc 7 1674, .inc 6 1675, .jump 1672, .dec 6 1682 1677, .inc 7 1678,
  .dec 6 1681 1679, .inc 1 1680, .jump 1678, .jump 1672, .dec 7 1685 1683, .inc 2 1684,
  .jump 1682, .dec 4 1689 1686, .inc 6 1687, .inc 1 1688, .jump 1685, .dec 6 1692 1690,
  .inc 4 1691, .jump 1689, .dec 2 1700 1693, .inc 7 1694, .dec 6 1696 1695, .jump 1699,
  .dec 7 1699 1697, .inc 6 1698, .jump 1696, .jump 1692, .dec 7 1703 1701, .inc 2 1702,
  .jump 1700, .dec 1 1707 1704, .inc 7 1705, .inc 6 1706, .jump 1703, .dec 6 1713 1708,
  .inc 7 1709, .dec 6 1712 1710, .inc 1 1711, .jump 1709, .jump 1703, .dec 7 1717 1714,
  .inc 1 1715, .inc 1 1716, .jump 1713, .inc 1 1718, .dec 2 1726 1719, .inc 7 1720]

def mid35 : List Instruction := [
  .dec 6 1722 1721, .jump 1725, .dec 7 1725 1723, .inc 6 1724, .jump 1722, .jump 1718,
  .dec 7 1729 1727, .inc 2 1728, .jump 1726, .dec 1 1733 1730, .inc 7 1731, .inc 6 1732,
  .jump 1729, .dec 6 1739 1734, .inc 7 1735, .dec 6 1738 1736, .inc 1 1737, .jump 1735,
  .jump 1729, .dec 7 1743 1740, .inc 1 1741, .inc 1 1742, .jump 1739, .inc 1 1744,
  .dec 1 1747 1745, .inc 6 1746, .jump 1744, .dec 2 1750 1748, .inc 1 1749, .jump 1747,
  .dec 1 1754 1751, .inc 7 1752, .inc 6 1753, .jump 1750, .dec 6 1760 1755, .inc 7 1756,
  .dec 6 1759 1757, .inc 1 1758, .jump 1756, .jump 1750, .dec 7 1763 1761, .inc 2 1762,
  .jump 1760, .inc 1 1764, .inc 1 1765, .inc 1 1766, .dec 1 1769 1767, .inc 6 1768]

def mid36 : List Instruction := [
  .jump 1766, .dec 2 1772 1770, .inc 1 1771, .jump 1769, .dec 1 1776 1773, .inc 7 1774,
  .inc 6 1775, .jump 1772, .dec 6 1782 1777, .inc 7 1778, .dec 6 1781 1779, .inc 1 1780,
  .jump 1778, .jump 1772, .dec 7 1785 1783, .inc 2 1784, .jump 1782, .dec 2 1793 1786,
  .inc 7 1787, .dec 6 1789 1788, .jump 1792, .dec 7 1792 1790, .inc 6 1791, .jump 1789,
  .jump 1785, .dec 7 1796 1794, .inc 2 1795, .jump 1793, .dec 1 1800 1797, .inc 7 1798,
  .inc 6 1799, .jump 1796, .dec 6 1806 1801, .inc 7 1802, .dec 6 1805 1803, .inc 1 1804,
  .jump 1802, .jump 1796, .dec 7 1810 1807, .inc 1 1808, .inc 1 1809, .jump 1806,
  .inc 1 1811, .dec 1 1814 1812, .inc 6 1813, .jump 1811, .dec 2 1817 1815, .inc 1 1816]

def mid37 : List Instruction := [
  .jump 1814, .dec 1 1821 1818, .inc 7 1819, .inc 6 1820, .jump 1817, .dec 6 1827 1822,
  .inc 7 1823, .dec 6 1826 1824, .inc 1 1825, .jump 1823, .jump 1817, .dec 7 1830 1828,
  .inc 2 1829, .jump 1827, .dec 2 1838 1831, .inc 7 1832, .dec 6 1834 1833, .jump 1837,
  .dec 7 1837 1835, .inc 6 1836, .jump 1834, .jump 1830, .dec 7 1841 1839, .inc 2 1840,
  .jump 1838, .dec 1 1845 1842, .inc 7 1843, .inc 6 1844, .jump 1841, .dec 6 1851 1846,
  .inc 7 1847, .dec 6 1850 1848, .inc 1 1849, .jump 1847, .jump 1841, .dec 7 1855 1852,
  .inc 1 1853, .inc 1 1854, .jump 1851, .inc 1 1856, .dec 1 1859 1857, .inc 6 1858,
  .jump 1856, .dec 2 1862 1860, .inc 1 1861, .jump 1859, .dec 1 1866 1863, .inc 7 1864]

def mid38 : List Instruction := [
  .inc 6 1865, .jump 1862, .dec 6 1872 1867, .inc 7 1868, .dec 6 1871 1869, .inc 1 1870,
  .jump 1868, .jump 1862, .dec 7 1875 1873, .inc 2 1874, .jump 1872, .dec 3 1879 1876,
  .inc 6 1877, .inc 1 1878, .jump 1875, .dec 6 1882 1880, .inc 3 1881, .jump 1879,
  .dec 2 1890 1883, .inc 7 1884, .dec 6 1886 1885, .jump 1889, .dec 7 1889 1887, .inc 6 1888,
  .jump 1886, .jump 1882, .dec 7 1893 1891, .inc 2 1892, .jump 1890, .dec 1 1897 1894,
  .inc 7 1895, .inc 6 1896, .jump 1893, .dec 6 1903 1898, .inc 7 1899, .dec 6 1902 1900,
  .inc 1 1901, .jump 1899, .jump 1893, .dec 7 1907 1904, .inc 1 1905, .inc 1 1906,
  .jump 1903, .inc 1 1908, .dec 1 1911 1909, .inc 6 1910, .jump 1908, .dec 2 1914 1912]

def mid39 : List Instruction := [
  .inc 1 1913, .jump 1911, .dec 1 1918 1915, .inc 7 1916, .inc 6 1917, .jump 1914,
  .dec 6 1924 1919, .inc 7 1920, .dec 6 1923 1921, .inc 1 1922, .jump 1920, .jump 1914,
  .dec 7 1927 1925, .inc 2 1926, .jump 1924, .dec 4 1931 1928, .inc 6 1929, .inc 1 1930,
  .jump 1927, .dec 6 1934 1932, .inc 4 1933, .jump 1931, .dec 2 1942 1935, .inc 7 1936,
  .dec 6 1938 1937, .jump 1941, .dec 7 1941 1939, .inc 6 1940, .jump 1938, .jump 1934,
  .dec 7 1945 1943, .inc 2 1944, .jump 1942, .dec 1 1949 1946, .inc 7 1947, .inc 6 1948,
  .jump 1945, .dec 6 1955 1950, .inc 7 1951, .dec 6 1954 1952, .inc 1 1953, .jump 1951,
  .jump 1945, .dec 7 1959 1956, .inc 1 1957, .inc 1 1958, .jump 1955, .inc 1 1960]

def mid40 : List Instruction := [
  .dec 1 1963 1961, .inc 6 1962, .jump 1960, .dec 2 1966 1964, .inc 1 1965, .jump 1963,
  .dec 1 1970 1967, .inc 7 1968, .inc 6 1969, .jump 1966, .dec 6 1976 1971, .inc 7 1972,
  .dec 6 1975 1973, .inc 1 1974, .jump 1972, .jump 1966, .dec 7 1979 1977, .inc 2 1978,
  .jump 1976, .dec 5 1983 1980, .inc 6 1981, .inc 1 1982, .jump 1979, .dec 6 1986 1984,
  .inc 5 1985, .jump 1983, .dec 2 1994 1987, .inc 7 1988, .dec 6 1990 1989, .jump 1993,
  .dec 7 1993 1991, .inc 6 1992, .jump 1990, .jump 1986, .dec 7 1997 1995, .inc 2 1996,
  .jump 1994, .dec 1 2001 1998, .inc 7 1999, .inc 6 2000, .jump 1997, .dec 6 2007 2002,
  .inc 7 2003, .dec 6 2006 2004, .inc 1 2005, .jump 2003, .jump 1997, .dec 7 2011 2008]

def mid41 : List Instruction := [
  .inc 1 2009, .inc 1 2010, .jump 2007, .inc 1 2012, .dec 1 2015 2013, .inc 6 2014,
  .jump 2012, .dec 2 2018 2016, .inc 1 2017, .jump 2015, .dec 1 2022 2019, .inc 7 2020,
  .inc 6 2021, .jump 2018, .dec 6 2028 2023, .inc 7 2024, .dec 6 2027 2025, .inc 1 2026,
  .jump 2024, .jump 2018, .dec 7 2031 2029, .inc 2 2030, .jump 2028, .dec 3 2035 2032,
  .inc 6 2033, .inc 1 2034, .jump 2031, .dec 6 2038 2036, .inc 3 2037, .jump 2035,
  .dec 1 2041 2039, .inc 6 2040, .jump 2038, .dec 2 2044 2042, .inc 1 2043, .jump 2041,
  .dec 1 2048 2045, .inc 7 2046, .inc 6 2047, .jump 2044, .dec 6 2054 2049, .inc 7 2050,
  .dec 6 2053 2051, .inc 1 2052, .jump 2050, .jump 2044, .dec 7 2057 2055, .inc 2 2056]

def mid42 : List Instruction := [
  .jump 2054, .dec 5 2061 2058, .inc 6 2059, .inc 1 2060, .jump 2057, .dec 6 2064 2062,
  .inc 5 2063, .jump 2061, .dec 1 2067 2065, .inc 6 2066, .jump 2064, .dec 2 2070 2068,
  .inc 1 2069, .jump 2067, .dec 1 2074 2071, .inc 7 2072, .inc 6 2073, .jump 2070,
  .dec 6 2080 2075, .inc 7 2076, .dec 6 2079 2077, .inc 1 2078, .jump 2076, .jump 2070,
  .dec 7 2083 2081, .inc 2 2082, .jump 2080, .dec 5 2087 2084, .inc 6 2085, .inc 1 2086,
  .jump 2083, .dec 6 2090 2088, .inc 5 2089, .jump 2087, .dec 2 2098 2091, .inc 7 2092,
  .dec 6 2094 2093, .jump 2097, .dec 7 2097 2095, .inc 6 2096, .jump 2094, .jump 2090,
  .dec 7 2101 2099, .inc 2 2100, .jump 2098, .dec 1 2105 2102, .inc 7 2103, .inc 6 2104]

def mid43 : List Instruction := [
  .jump 2101, .dec 6 2111 2106, .inc 7 2107, .dec 6 2110 2108, .inc 1 2109, .jump 2107,
  .jump 2101, .dec 7 2115 2112, .inc 1 2113, .inc 1 2114, .jump 2111, .inc 1 2116,
  .inc 1 2117, .dec 2 2125 2118, .inc 7 2119, .dec 6 2121 2120, .jump 2124, .dec 7 2124 2122,
  .inc 6 2123, .jump 2121, .jump 2117, .dec 7 2128 2126, .inc 2 2127, .jump 2125,
  .dec 1 2132 2129, .inc 7 2130, .inc 6 2131, .jump 2128, .dec 6 2138 2133, .inc 7 2134,
  .dec 6 2137 2135, .inc 1 2136, .jump 2134, .jump 2128, .dec 7 2142 2139, .inc 1 2140,
  .inc 1 2141, .jump 2138, .inc 1 2143, .dec 1 2146 2144, .inc 6 2145, .jump 2143,
  .dec 2 2149 2147, .inc 1 2148, .jump 2146, .dec 1 2153 2150, .inc 7 2151, .inc 6 2152]

def mid44 : List Instruction := [
  .jump 2149, .dec 6 2159 2154, .inc 7 2155, .dec 6 2158 2156, .inc 1 2157, .jump 2155,
  .jump 2149, .dec 7 2162 2160, .inc 2 2161, .jump 2159, .dec 4 2166 2163, .inc 6 2164,
  .inc 1 2165, .jump 2162, .dec 6 2169 2167, .inc 4 2168, .jump 2166, .dec 1 2172 2170,
  .inc 6 2171, .jump 2169, .dec 2 2175 2173, .inc 1 2174, .jump 2172, .dec 1 2179 2176,
  .inc 7 2177, .inc 6 2178, .jump 2175, .dec 6 2185 2180, .inc 7 2181, .dec 6 2184 2182,
  .inc 1 2183, .jump 2181, .jump 2175, .dec 7 2188 2186, .inc 2 2187, .jump 2185,
  .dec 5 2192 2189, .inc 6 2190, .inc 1 2191, .jump 2188, .dec 6 2195 2193, .inc 5 2194,
  .jump 2192, .dec 2 2203 2196, .inc 7 2197, .dec 6 2199 2198, .jump 2202, .dec 7 2202 2200]

def mid45 : List Instruction := [
  .inc 6 2201, .jump 2199, .jump 2195, .dec 7 2206 2204, .inc 2 2205, .jump 2203,
  .dec 1 2210 2207, .inc 7 2208, .inc 6 2209, .jump 2206, .dec 6 2216 2211, .inc 7 2212,
  .dec 6 2215 2213, .inc 1 2214, .jump 2212, .jump 2206, .dec 7 2220 2217, .inc 1 2218,
  .inc 1 2219, .jump 2216, .inc 1 2221, .dec 2 2229 2222, .inc 7 2223, .dec 6 2225 2224,
  .jump 2228, .dec 7 2228 2226, .inc 6 2227, .jump 2225, .jump 2221, .dec 7 2232 2230,
  .inc 2 2231, .jump 2229, .dec 1 2236 2233, .inc 7 2234, .inc 6 2235, .jump 2232,
  .dec 6 2242 2237, .inc 7 2238, .dec 6 2241 2239, .inc 1 2240, .jump 2238, .jump 2232,
  .dec 7 2246 2243, .inc 1 2244, .inc 1 2245, .jump 2242, .inc 1 2247, .dec 2 2255 2248]

def mid46 : List Instruction := [
  .inc 7 2249, .dec 6 2251 2250, .jump 2254, .dec 7 2254 2252, .inc 6 2253, .jump 2251,
  .jump 2247, .dec 7 2258 2256, .inc 2 2257, .jump 2255, .dec 1 2262 2259, .inc 7 2260,
  .inc 6 2261, .jump 2258, .dec 6 2268 2263, .inc 7 2264, .dec 6 2267 2265, .inc 1 2266,
  .jump 2264, .jump 2258, .dec 7 2272 2269, .inc 1 2270, .inc 1 2271, .jump 2268,
  .inc 1 2273, .dec 1 2276 2274, .inc 6 2275, .jump 2273, .dec 2 2279 2277, .inc 1 2278,
  .jump 2276, .dec 1 2283 2280, .inc 7 2281, .inc 6 2282, .jump 2279, .dec 6 2289 2284,
  .inc 7 2285, .dec 6 2288 2286, .inc 1 2287, .jump 2285, .jump 2279, .dec 7 2292 2290,
  .inc 2 2291, .jump 2289, .dec 4 2296 2293, .inc 6 2294, .inc 1 2295, .jump 2292]

def mid47 : List Instruction := [
  .dec 6 2299 2297, .inc 4 2298, .jump 2296, .dec 1 2302 2300, .inc 6 2301, .jump 2299,
  .dec 2 2305 2303, .inc 1 2304, .jump 2302, .dec 1 2309 2306, .inc 7 2307, .inc 6 2308,
  .jump 2305, .dec 6 2315 2310, .inc 7 2311, .dec 6 2314 2312, .inc 1 2313, .jump 2311,
  .jump 2305, .dec 7 2318 2316, .inc 2 2317, .jump 2315, .dec 5 2322 2319, .inc 6 2320,
  .inc 1 2321, .jump 2318, .dec 6 2325 2323, .inc 5 2324, .jump 2322, .dec 2 2333 2326,
  .inc 7 2327, .dec 6 2329 2328, .jump 2332, .dec 7 2332 2330, .inc 6 2331, .jump 2329,
  .jump 2325, .dec 7 2336 2334, .inc 2 2335, .jump 2333, .dec 1 2340 2337, .inc 7 2338,
  .inc 6 2339, .jump 2336, .dec 6 2346 2341, .inc 7 2342, .dec 6 2345 2343, .inc 1 2344]

def mid48 : List Instruction := [
  .jump 2342, .jump 2336, .dec 7 2350 2347, .inc 1 2348, .inc 1 2349, .jump 2346,
  .inc 1 2351, .dec 1 2354 2352, .inc 6 2353, .jump 2351, .dec 2 2357 2355, .inc 1 2356,
  .jump 2354, .dec 1 2361 2358, .inc 7 2359, .inc 6 2360, .jump 2357, .dec 6 2367 2362,
  .inc 7 2363, .dec 6 2366 2364, .inc 1 2365, .jump 2363, .jump 2357, .dec 7 2370 2368,
  .inc 2 2369, .jump 2367, .dec 4 2374 2371, .inc 6 2372, .inc 1 2373, .jump 2370,
  .dec 6 2377 2375, .inc 4 2376, .jump 2374, .dec 1 2380 2378, .inc 6 2379, .jump 2377,
  .dec 2 2383 2381, .inc 1 2382, .jump 2380, .dec 1 2387 2384, .inc 7 2385, .inc 6 2386,
  .jump 2383, .dec 6 2393 2388, .inc 7 2389, .dec 6 2392 2390, .inc 1 2391, .jump 2389]

def mid49 : List Instruction := [
  .jump 2383, .dec 7 2396 2394, .inc 2 2395, .jump 2393, .dec 3 2400 2397, .inc 6 2398,
  .inc 1 2399, .jump 2396, .dec 6 2403 2401, .inc 3 2402, .jump 2400, .dec 2 2411 2404,
  .inc 7 2405, .dec 6 2407 2406, .jump 2410, .dec 7 2410 2408, .inc 6 2409, .jump 2407,
  .jump 2403, .dec 7 2414 2412, .inc 2 2413, .jump 2411, .dec 1 2418 2415, .inc 7 2416,
  .inc 6 2417, .jump 2414, .dec 6 2424 2419, .inc 7 2420, .dec 6 2423 2421, .inc 1 2422,
  .jump 2420, .jump 2414, .dec 7 2428 2425, .inc 1 2426, .inc 1 2427, .jump 2424,
  .inc 1 2429, .dec 1 2432 2430, .inc 6 2431, .jump 2429, .dec 2 2435 2433, .inc 1 2434,
  .jump 2432, .dec 1 2439 2436, .inc 7 2437, .inc 6 2438, .jump 2435, .dec 6 2445 2440]

def mid50 : List Instruction := [
  .inc 7 2441, .dec 6 2444 2442, .inc 1 2443, .jump 2441, .jump 2435, .dec 7 2448 2446,
  .inc 2 2447, .jump 2445, .dec 3 2452 2449, .inc 6 2450, .inc 1 2451, .jump 2448,
  .dec 6 2455 2453, .inc 3 2454, .jump 2452, .dec 1 2458 2456, .inc 6 2457, .jump 2455,
  .dec 2 2461 2459, .inc 1 2460, .jump 2458, .dec 1 2465 2462, .inc 7 2463, .inc 6 2464,
  .jump 2461, .dec 6 2471 2466, .inc 7 2467, .dec 6 2470 2468, .inc 1 2469, .jump 2467,
  .jump 2461, .dec 7 2474 2472, .inc 2 2473, .jump 2471, .dec 5 2478 2475, .inc 6 2476,
  .inc 1 2477, .jump 2474, .dec 6 2481 2479, .inc 5 2480, .jump 2478, .dec 2 2489 2482,
  .inc 7 2483, .dec 6 2485 2484, .jump 2488, .dec 7 2488 2486, .inc 6 2487, .jump 2485]

def mid51 : List Instruction := [
  .jump 2481, .dec 7 2492 2490, .inc 2 2491, .jump 2489, .dec 1 2496 2493, .inc 7 2494,
  .inc 6 2495, .jump 2492, .dec 6 2502 2497, .inc 7 2498, .dec 6 2501 2499, .inc 1 2500,
  .jump 2498, .jump 2492, .dec 7 2506 2503, .inc 1 2504, .inc 1 2505, .jump 2502,
  .inc 1 2507, .dec 2 2515 2508, .inc 7 2509, .dec 6 2511 2510, .jump 2514, .dec 7 2514 2512,
  .inc 6 2513, .jump 2511, .jump 2507, .dec 7 2518 2516, .inc 2 2517, .jump 2515,
  .dec 1 2522 2519, .inc 7 2520, .inc 6 2521, .jump 2518, .dec 6 2528 2523, .inc 7 2524,
  .dec 6 2527 2525, .inc 1 2526, .jump 2524, .jump 2518, .dec 7 2532 2529, .inc 1 2530,
  .inc 1 2531, .jump 2528, .dec 2 2540 2533, .inc 7 2534, .dec 6 2536 2535, .jump 2539]

def mid52 : List Instruction := [
  .dec 7 2539 2537, .inc 6 2538, .jump 2536, .jump 2532, .dec 7 2543 2541, .inc 2 2542,
  .jump 2540, .dec 1 2547 2544, .inc 7 2545, .inc 6 2546, .jump 2543, .dec 6 2553 2548,
  .inc 7 2549, .dec 6 2552 2550, .inc 1 2551, .jump 2549, .jump 2543, .dec 7 2557 2554,
  .inc 1 2555, .inc 1 2556, .jump 2553, .dec 1 2560 2558, .inc 6 2559, .jump 2557,
  .dec 2 2563 2561, .inc 1 2562, .jump 2560, .dec 1 2567 2564, .inc 7 2565, .inc 6 2566,
  .jump 2563, .dec 6 2573 2568, .inc 7 2569, .dec 6 2572 2570, .inc 1 2571, .jump 2569,
  .jump 2563, .dec 7 2576 2574, .inc 2 2575, .jump 2573, .dec 4 2580 2577, .inc 6 2578,
  .inc 1 2579, .jump 2576, .dec 6 2583 2581, .inc 4 2582, .jump 2580, .dec 1 2586 2584]

def mid53 : List Instruction := [
  .inc 6 2585, .jump 2583, .dec 2 2589 2587, .inc 1 2588, .jump 2586, .dec 1 2593 2590,
  .inc 7 2591, .inc 6 2592, .jump 2589, .dec 6 2599 2594, .inc 7 2595, .dec 6 2598 2596,
  .inc 1 2597, .jump 2595, .jump 2589, .dec 7 2602 2600, .inc 2 2601, .jump 2599,
  .dec 5 2606 2603, .inc 6 2604, .inc 1 2605, .jump 2602, .dec 6 2609 2607, .inc 5 2608,
  .jump 2606, .dec 2 2617 2610, .inc 7 2611, .dec 6 2613 2612, .jump 2616, .dec 7 2616 2614,
  .inc 6 2615, .jump 2613, .jump 2609, .dec 7 2620 2618, .inc 2 2619, .jump 2617,
  .dec 1 2624 2621, .inc 7 2622, .inc 6 2623, .jump 2620, .dec 6 2630 2625, .inc 7 2626,
  .dec 6 2629 2627, .inc 1 2628, .jump 2626, .jump 2620, .dec 7 2634 2631, .inc 1 2632]

def mid54 : List Instruction := [
  .inc 1 2633, .jump 2630, .inc 1 2635, .dec 1 2638 2636, .inc 6 2637, .jump 2635,
  .dec 2 2641 2639, .inc 1 2640, .jump 2638, .dec 1 2645 2642, .inc 7 2643, .inc 6 2644,
  .jump 2641, .dec 6 2651 2646, .inc 7 2647, .dec 6 2650 2648, .inc 1 2649, .jump 2647,
  .jump 2641, .dec 7 2654 2652, .inc 2 2653, .jump 2651, .dec 5 2658 2655, .inc 6 2656,
  .inc 1 2657, .jump 2654, .dec 6 2661 2659, .inc 5 2660, .jump 2658, .dec 2 2669 2662,
  .inc 7 2663, .dec 6 2665 2664, .jump 2668, .dec 7 2668 2666, .inc 6 2667, .jump 2665,
  .jump 2661, .dec 7 2672 2670, .inc 2 2671, .jump 2669, .dec 1 2676 2673, .inc 7 2674,
  .inc 6 2675, .jump 2672, .dec 6 2682 2677, .inc 7 2678, .dec 6 2681 2679, .inc 1 2680]

def mid55 : List Instruction := [
  .jump 2678, .jump 2672, .dec 7 2686 2683, .inc 1 2684, .inc 1 2685, .jump 2682,
  .inc 1 2687, .dec 1 2690 2688, .inc 6 2689, .jump 2687, .dec 2 2693 2691, .inc 1 2692,
  .jump 2690, .dec 1 2697 2694, .inc 7 2695, .inc 6 2696, .jump 2693, .dec 6 2703 2698,
  .inc 7 2699, .dec 6 2702 2700, .inc 1 2701, .jump 2699, .jump 2693, .dec 7 2706 2704,
  .inc 2 2705, .jump 2703, .inc 1 2707, .inc 1 2708, .inc 1 2709, .dec 2 2717 2710,
  .inc 7 2711, .dec 6 2713 2712, .jump 2716, .dec 7 2716 2714, .inc 6 2715, .jump 2713,
  .jump 2709, .dec 7 2720 2718, .inc 2 2719, .jump 2717, .dec 1 2724 2721, .inc 7 2722,
  .inc 6 2723, .jump 2720, .dec 6 2730 2725, .inc 7 2726, .dec 6 2729 2727, .inc 1 2728]

def mid56 : List Instruction := [
  .jump 2726, .jump 2720, .dec 7 2734 2731, .inc 1 2732, .inc 1 2733, .jump 2730,
  .dec 1 2737 2735, .inc 6 2736, .jump 2734, .dec 2 2740 2738, .inc 1 2739, .jump 2737,
  .dec 1 2744 2741, .inc 7 2742, .inc 6 2743, .jump 2740, .dec 6 2750 2745, .inc 7 2746,
  .dec 6 2749 2747, .inc 1 2748, .jump 2746, .jump 2740, .dec 7 2753 2751, .inc 2 2752,
  .jump 2750, .inc 1 2754, .inc 1 2755, .inc 1 2756, .dec 1 2759 2757, .inc 6 2758,
  .jump 2756, .dec 2 2762 2760, .inc 1 2761, .jump 2759, .dec 1 2766 2763, .inc 7 2764,
  .inc 6 2765, .jump 2762, .dec 6 2772 2767, .inc 7 2768, .dec 6 2771 2769, .inc 1 2770,
  .jump 2768, .jump 2762, .dec 7 2775 2773, .inc 2 2774, .jump 2772, .dec 1 2778 2776]

def mid57 : List Instruction := [
  .inc 6 2777, .jump 2775, .dec 2 2781 2779, .inc 1 2780, .jump 2778, .dec 1 2785 2782,
  .inc 7 2783, .inc 6 2784, .jump 2781, .dec 6 2791 2786, .inc 7 2787, .dec 6 2790 2788,
  .inc 1 2789, .jump 2787, .jump 2781, .dec 7 2794 2792, .inc 2 2793, .jump 2791,
  .dec 4 2798 2795, .inc 6 2796, .inc 1 2797, .jump 2794, .dec 6 2801 2799, .inc 4 2800,
  .jump 2798, .dec 2 2809 2802, .inc 7 2803, .dec 6 2805 2804, .jump 2808, .dec 7 2808 2806,
  .inc 6 2807, .jump 2805, .jump 2801, .dec 7 2812 2810, .inc 2 2811, .jump 2809,
  .dec 1 2816 2813, .inc 7 2814, .inc 6 2815, .jump 2812, .dec 6 2822 2817, .inc 7 2818,
  .dec 6 2821 2819, .inc 1 2820, .jump 2818, .jump 2812, .dec 7 2826 2823, .inc 1 2824]

def mid58 : List Instruction := [
  .inc 1 2825, .jump 2822, .inc 1 2827, .dec 1 2830 2828, .inc 6 2829, .jump 2827,
  .dec 2 2833 2831, .inc 1 2832, .jump 2830, .dec 1 2837 2834, .inc 7 2835, .inc 6 2836,
  .jump 2833, .dec 6 2843 2838, .inc 7 2839, .dec 6 2842 2840, .inc 1 2841, .jump 2839,
  .jump 2833, .dec 7 2846 2844, .inc 2 2845, .jump 2843, .dec 5 2850 2847, .inc 6 2848,
  .inc 1 2849, .jump 2846, .dec 6 2853 2851, .inc 5 2852, .jump 2850, .dec 2 2861 2854,
  .inc 7 2855, .dec 6 2857 2856, .jump 2860, .dec 7 2860 2858, .inc 6 2859, .jump 2857,
  .jump 2853, .dec 7 2864 2862, .inc 2 2863, .jump 2861, .dec 1 2868 2865, .inc 7 2866,
  .inc 6 2867, .jump 2864, .dec 6 2874 2869, .inc 7 2870, .dec 6 2873 2871, .inc 1 2872]

def mid59 : List Instruction := [
  .jump 2870, .jump 2864, .dec 7 2878 2875, .inc 1 2876, .inc 1 2877, .jump 2874,
  .inc 1 2879, .dec 2 2887 2880, .inc 7 2881, .dec 6 2883 2882, .jump 2886, .dec 7 2886 2884,
  .inc 6 2885, .jump 2883, .jump 2879, .dec 7 2890 2888, .inc 2 2889, .jump 2887,
  .dec 1 2894 2891, .inc 7 2892, .inc 6 2893, .jump 2890, .dec 6 2900 2895, .inc 7 2896,
  .dec 6 2899 2897, .inc 1 2898, .jump 2896, .jump 2890, .dec 7 2904 2901, .inc 1 2902,
  .inc 1 2903, .jump 2900, .inc 1 2905, .dec 2 2913 2906, .inc 7 2907, .dec 6 2909 2908,
  .jump 2912, .dec 7 2912 2910, .inc 6 2911, .jump 2909, .jump 2905, .dec 7 2916 2914,
  .inc 2 2915, .jump 2913, .dec 1 2920 2917, .inc 7 2918, .inc 6 2919, .jump 2916]

def mid60 : List Instruction := [
  .dec 6 2926 2921, .inc 7 2922, .dec 6 2925 2923, .inc 1 2924, .jump 2922, .jump 2916,
  .dec 7 2930 2927, .inc 1 2928, .inc 1 2929, .jump 2926, .dec 1 2933 2931, .inc 6 2932,
  .jump 2930, .dec 2 2936 2934, .inc 1 2935, .jump 2933, .dec 1 2940 2937, .inc 7 2938,
  .inc 6 2939, .jump 2936, .dec 6 2946 2941, .inc 7 2942, .dec 6 2945 2943, .inc 1 2944,
  .jump 2942, .jump 2936, .dec 7 2949 2947, .inc 2 2948, .jump 2946, .dec 5 2953 2950,
  .inc 6 2951, .inc 1 2952, .jump 2949, .dec 6 2956 2954, .inc 5 2955, .jump 2953,
  .dec 1 2959 2957, .inc 6 2958, .jump 2956, .dec 2 2962 2960, .inc 1 2961, .jump 2959,
  .dec 1 2966 2963, .inc 7 2964, .inc 6 2965, .jump 2962, .dec 6 2972 2967, .inc 7 2968]

def mid61 : List Instruction := [
  .dec 6 2971 2969, .inc 1 2970, .jump 2968, .jump 2962, .dec 7 2975 2973, .inc 2 2974,
  .jump 2972, .dec 4 2979 2976, .inc 6 2977, .inc 1 2978, .jump 2975, .dec 6 2982 2980,
  .inc 4 2981, .jump 2979, .dec 1 2985 2983, .inc 6 2984, .jump 2982, .dec 2 2988 2986,
  .inc 1 2987, .jump 2985, .dec 1 2992 2989, .inc 7 2990, .inc 6 2991, .jump 2988,
  .dec 6 2998 2993, .inc 7 2994, .dec 6 2997 2995, .inc 1 2996, .jump 2994, .jump 2988,
  .dec 7 3001 2999, .inc 2 3000, .jump 2998, .dec 5 3005 3002, .inc 6 3003, .inc 1 3004,
  .jump 3001, .dec 6 3008 3006, .inc 5 3007, .jump 3005, .dec 2 3016 3009, .inc 7 3010,
  .dec 6 3012 3011, .jump 3015, .dec 7 3015 3013, .inc 6 3014, .jump 3012, .jump 3008]

def mid62 : List Instruction := [
  .dec 7 3019 3017, .inc 2 3018, .jump 3016, .dec 1 3023 3020, .inc 7 3021, .inc 6 3022,
  .jump 3019, .dec 6 3029 3024, .inc 7 3025, .dec 6 3028 3026, .inc 1 3027, .jump 3025,
  .jump 3019, .dec 7 3033 3030, .inc 1 3031, .inc 1 3032, .jump 3029, .inc 1 3034,
  .inc 1 3035, .dec 2 3043 3036, .inc 7 3037, .dec 6 3039 3038, .jump 3042, .dec 7 3042 3040,
  .inc 6 3041, .jump 3039, .jump 3035, .dec 7 3046 3044, .inc 2 3045, .jump 3043,
  .dec 1 3050 3047, .inc 7 3048, .inc 6 3049, .jump 3046, .dec 6 3056 3051, .inc 7 3052,
  .dec 6 3055 3053, .inc 1 3054, .jump 3052, .jump 3046, .dec 7 3060 3057, .inc 1 3058,
  .inc 1 3059, .jump 3056, .inc 1 3061, .dec 1 3064 3062, .inc 6 3063, .jump 3061]

def mid63 : List Instruction := [
  .dec 2 3067 3065, .inc 1 3066, .jump 3064, .dec 1 3071 3068, .inc 7 3069, .inc 6 3070,
  .jump 3067, .dec 6 3077 3072, .inc 7 3073, .dec 6 3076 3074, .inc 1 3075, .jump 3073,
  .jump 3067, .dec 7 3080 3078, .inc 2 3079, .jump 3077, .dec 4 3084 3081, .inc 6 3082,
  .inc 1 3083, .jump 3080, .dec 6 3087 3085, .inc 4 3086, .jump 3084, .dec 1 3090 3088,
  .inc 6 3089, .jump 3087, .dec 2 3093 3091, .inc 1 3092, .jump 3090, .dec 1 3097 3094,
  .inc 7 3095, .inc 6 3096, .jump 3093, .dec 6 3103 3098, .inc 7 3099, .dec 6 3102 3100,
  .inc 1 3101, .jump 3099, .jump 3093, .dec 7 3106 3104, .inc 2 3105, .jump 3103,
  .dec 4 3110 3107, .inc 6 3108, .inc 1 3109, .jump 3106, .dec 6 3113 3111, .inc 4 3112]

def mid64 : List Instruction := [
  .jump 3110, .dec 1 3116 3114, .inc 6 3115, .jump 3113, .dec 2 3119 3117, .inc 1 3118,
  .jump 3116, .dec 1 3123 3120, .inc 7 3121, .inc 6 3122, .jump 3119, .dec 6 3129 3124,
  .inc 7 3125, .dec 6 3128 3126, .inc 1 3127, .jump 3125, .jump 3119, .dec 7 3132 3130,
  .inc 2 3131, .jump 3129, .dec 5 3136 3133, .inc 6 3134, .inc 1 3135, .jump 3132,
  .dec 6 3139 3137, .inc 5 3138, .jump 3136, .dec 2 3147 3140, .inc 7 3141, .dec 6 3143 3142,
  .jump 3146, .dec 7 3146 3144, .inc 6 3145, .jump 3143, .jump 3139, .dec 7 3150 3148,
  .inc 2 3149, .jump 3147, .dec 1 3154 3151, .inc 7 3152, .inc 6 3153, .jump 3150,
  .dec 6 3160 3155, .inc 7 3156, .dec 6 3159 3157, .inc 1 3158, .jump 3156, .jump 3150]

def mid65 : List Instruction := [
  .dec 7 3164 3161, .inc 1 3162, .inc 1 3163, .jump 3160, .inc 1 3165, .inc 1 3166,
  .dec 2 3174 3167, .inc 7 3168, .dec 6 3170 3169, .jump 3173, .dec 7 3173 3171, .inc 6 3172,
  .jump 3170, .jump 3166, .dec 7 3177 3175, .inc 2 3176, .jump 3174, .dec 1 3181 3178,
  .inc 7 3179, .inc 6 3180, .jump 3177, .dec 6 3187 3182, .inc 7 3183, .dec 6 3186 3184,
  .inc 1 3185, .jump 3183, .jump 3177, .dec 7 3191 3188, .inc 1 3189, .inc 1 3190,
  .jump 3187, .inc 1 3192, .dec 2 3200 3193, .inc 7 3194, .dec 6 3196 3195, .jump 3199,
  .dec 7 3199 3197, .inc 6 3198, .jump 3196, .jump 3192, .dec 7 3203 3201, .inc 2 3202,
  .jump 3200, .dec 1 3207 3204, .inc 7 3205, .inc 6 3206, .jump 3203, .dec 6 3213 3208]

def mid66 : List Instruction := [
  .inc 7 3209, .dec 6 3212 3210, .inc 1 3211, .jump 3209, .jump 3203, .dec 7 3217 3214,
  .inc 1 3215, .inc 1 3216, .jump 3213, .inc 1 3218, .dec 1 3221 3219, .inc 6 3220,
  .jump 3218, .dec 2 3224 3222, .inc 1 3223, .jump 3221, .dec 1 3228 3225, .inc 7 3226,
  .inc 6 3227, .jump 3224, .dec 6 3234 3229, .inc 7 3230, .dec 6 3233 3231, .inc 1 3232,
  .jump 3230, .jump 3224, .dec 7 3237 3235, .inc 2 3236, .jump 3234, .dec 4 3241 3238,
  .inc 6 3239, .inc 1 3240, .jump 3237, .dec 6 3244 3242, .inc 4 3243, .jump 3241,
  .dec 1 3247 3245, .inc 6 3246, .jump 3244, .dec 2 3250 3248, .inc 1 3249, .jump 3247,
  .dec 1 3254 3251, .inc 7 3252, .inc 6 3253, .jump 3250, .dec 6 3260 3255, .inc 7 3256]

def mid67 : List Instruction := [
  .dec 6 3259 3257, .inc 1 3258, .jump 3256, .jump 3250, .dec 7 3263 3261, .inc 2 3262,
  .jump 3260, .dec 5 3267 3264, .inc 6 3265, .inc 1 3266, .jump 3263, .dec 6 3270 3268,
  .inc 5 3269, .jump 3267, .dec 2 3278 3271, .inc 7 3272, .dec 6 3274 3273, .jump 3277,
  .dec 7 3277 3275, .inc 6 3276, .jump 3274, .jump 3270, .dec 7 3281 3279, .inc 2 3280,
  .jump 3278, .dec 1 3285 3282, .inc 7 3283, .inc 6 3284, .jump 3281, .dec 6 3291 3286,
  .inc 7 3287, .dec 6 3290 3288, .inc 1 3289, .jump 3287, .jump 3281, .dec 7 3295 3292,
  .inc 1 3293, .inc 1 3294, .jump 3291, .inc 1 3296, .dec 2 3304 3297, .inc 7 3298,
  .dec 6 3300 3299, .jump 3303, .dec 7 3303 3301, .inc 6 3302, .jump 3300, .jump 3296]

def mid68 : List Instruction := [
  .dec 7 3307 3305, .inc 2 3306, .jump 3304, .dec 1 3311 3308, .inc 7 3309, .inc 6 3310,
  .jump 3307, .dec 6 3317 3312, .inc 7 3313, .dec 6 3316 3314, .inc 1 3315, .jump 3313,
  .jump 3307, .dec 7 3321 3318, .inc 1 3319, .inc 1 3320, .jump 3317, .dec 4 3323 3322,
  .jump 3321, .dec 5 3325 3324, .jump 3323]

def mid : List Instruction := [mid0, mid1, mid2, mid3, mid4, mid5, mid6, mid7, mid8, mid9, mid10, mid11, mid12, mid13, mid14, mid15, mid16, mid17, mid18, mid19, mid20, mid21, mid22, mid23, mid24, mid25, mid26, mid27, mid28, mid29, mid30, mid31, mid32, mid33, mid34, mid35, mid36, mid37, mid38, mid39, mid40, mid41, mid42, mid43, mid44, mid45, mid46, mid47, mid48, mid49, mid50, mid51, mid52, mid53, mid54, mid55, mid56, mid57, mid58, mid59, mid60, mid61, mid62, mid63, mid64, mid65, mid66, mid67, mid68].flatten
def post0 : List Instruction := [
  .jump 39, .dec 4 3353 3327, .dec 1 3330 3328, .inc 6 3329, .jump 3327, .dec 2 3333 3331,
  .inc 1 3332, .jump 3330, .dec 1 3337 3334, .inc 7 3335, .inc 6 3336, .jump 3333,
  .dec 6 3343 3338, .inc 7 3339, .dec 6 3342 3340, .inc 1 3341, .jump 3339, .jump 3333,
  .dec 7 3346 3344, .inc 2 3345, .jump 3343, .dec 5 3350 3347, .inc 6 3348, .inc 1 3349,
  .jump 3346, .dec 6 3353 3351, .inc 5 3352, .jump 3350, .dec 5 3357 3354, .dec 5 3357 3355,
  .dec 5 3357 3356, .decHalt 5 3357, .dec 5 3359 3358, .jump 3357, .dec 2 3367 3360, .inc 7 3361,
  .dec 6 3363 3362, .jump 3366, .dec 7 3366 3364, .inc 6 3365, .jump 3363, .jump 3359,
  .dec 7 3370 3368, .inc 2 3369, .jump 3367, .dec 6 3373 3371, .inc 5 3372, .jump 3370]

def post1 : List Instruction := [
  .jump 0, .dec 1 3377 3375, .inc 6 3376, .jump 3374, .dec 2 3380 3378, .inc 1 3379,
  .jump 3377, .dec 1 3384 3381, .inc 7 3382, .inc 6 3383, .jump 3380, .dec 6 3390 3385,
  .inc 7 3386, .dec 6 3389 3387, .inc 1 3388, .jump 3386, .jump 3380, .dec 7 3393 3391,
  .inc 2 3392, .jump 3390, .dec 4 3397 3394, .inc 6 3395, .inc 1 3396, .jump 3393,
  .dec 6 3400 3398, .inc 4 3399, .jump 3397, .dec 2 3408 3401, .inc 7 3402, .dec 6 3404 3403,
  .jump 3407, .dec 7 3407 3405, .inc 6 3406, .jump 3404, .jump 3400, .dec 7 3411 3409,
  .inc 2 3410, .jump 3408, .dec 1 3415 3412, .inc 7 3413, .inc 6 3414, .jump 3411,
  .dec 6 3421 3416, .inc 7 3417, .dec 6 3420 3418, .inc 1 3419, .jump 3417, .jump 3411]

def post2 : List Instruction := [
  .dec 7 3425 3422, .inc 1 3423, .inc 1 3424, .jump 3421, .dec 1 3428 3426, .inc 6 3427,
  .jump 3425, .dec 6 3435 3429, .dec 5 3431 3430, .jump 3428, .inc 5 3432, .dec 6 3435 3433,
  .inc 5 3434, .jump 3432, .dec 5 3437 3436, .jump 3444, .dec 4 3441 3438, .inc 6 3439,
  .inc 1 3440, .jump 3437, .dec 6 3444 3442, .inc 4 3443, .jump 3441, .dec 5 0 3445,
  .jump 3444]

def post : List Instruction := [post0, post1, post2].flatten
def program (pc : Nat) : Instruction :=
  if pc < 40 then pre.getD pc .halt else if pc < 3325 then mid.getD (pc-40) .halt else post.getD (pc-3325) (.jump pc)

theorem mid_eq_compile : mid = compile C201.batchCode 40 3325 [] [] := by rfl

theorem mid_length : mid.length = 3285 := by decide

theorem batch_embedded : Embedded program C201.batchCode 40 3325 [] [] := by
  intro i hi
  have eqsize : C201.batchCode.size = 3285 := by rw [← compile_length C201.batchCode 40 3325 [] [], ← mid_eq_compile, mid_length]
  have ha : ¬ 40+i < 40 := by omega
  have hb : 40+i < 3325 := by omega
  simp only [program,if_neg ha,if_pos hb,Nat.add_sub_cancel_left]
  rw [mid_eq_compile, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa only [compile_length] using hi)]
  rfl

theorem selected_batch (n t stack c u v y delta tail : Nat) :
    Reaches program ⟨40,Frame.regs ⟨n,t,stack,c,u,v,pair y (pair delta tail)⟩⟩
      (some ⟨3325,(save ⟨n,t,stack,c,0,0,tail⟩ (C201.rowList (u+delta) (v+y) c u)).regs⟩) :=
  (C201.batch_eval n t stack c u v y delta tail).compiled program 40 3325 [] [] batch_embedded

end C201.Literal
#print axioms C201.Literal.selected_batch
